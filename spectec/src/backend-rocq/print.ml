open Il.Ast
open Util.Source
open Il.Walk

module StringSet = Set.Make(String)
module StringMap = Map.Make(String)
type rocq_env = {
  mutable tf_set : StringSet.t;
  mutable il_env : Il.Env.t;
  mutable proj_set : StringSet.t;
  mutable wf_lemma_map : bool StringMap.t;
  mutable typ_to_wf_map : text StringMap.t;
  mutable axiom_set : StringSet.t
}

let new_env () = {
  tf_set = StringSet.empty;
  il_env = Il.Env.empty;
  proj_set = StringSet.empty;
  wf_lemma_map = StringMap.empty;
  typ_to_wf_map = StringMap.empty;
  axiom_set = StringSet.empty
}

let iter_prem_rels_list = ["List.Forall"; "List.Forall2"; "List_Forall3"]
let iter_exp_lst_funcs = ["seq.map"; "list_zipWith"; "list_map3"]
let sup_iter_prem_rels_list = ["List_Foralli"]
let iter_exp_opt_funcs = ["option_map"; "option_zipWith"; "option_map3"]
let error at msg = Util.Error.error at "Rocq translation" msg 

let env_ref = ref (new_env ())

let reduce_typ env typ =
  let Ok typ' | Error typ' = Il.Eval.reduce_typ env typ in typ'

let is_let p =
  match p.it with
  | LetPr _ -> true
  | _ -> false

let rec list_split (f : 'a -> bool) = function 
  | [] -> ([], [])
  | x :: xs when f x -> let x_true, x_false = list_split f xs in
    (x :: x_true, x_false)
  | xs -> ([], xs)

let rec is_type_family t = 
  match t.it with
  | VarT (id, _) -> StringSet.mem id.it !env_ref.tf_set
  | IterT (t', _) -> is_type_family t'
  | TupT typs -> List.exists (fun (_, t') -> is_type_family t') typs
  | _ -> false

let is_type_family_param p =
  match p.it with
  | ExpP (_, t) -> is_type_family t
  | _ -> false

let get_type_var t = 
  match t.it with
  | VarT (id, _) when not (Il.Env.mem_typ !env_ref.il_env id) -> [id.it]
  | _ -> []

let needs_inh_class e =
  match e.it with
  | IdxE _ | TheE _ -> (get_type_var e.note, false)
  | _ -> ([], true)

let needs_inh_class_path p = 
  match p.it with
  | IdxP _ -> (get_type_var p.note, false)
  | _ -> ([], true)

type exptype =
  | LHS
  | RHS
  | REL

let var_prefix = "var_"

(* let render_rule_id rel_id id = rel_id ^ "__" ^ id  *)

let reserved_ids = 
  ["N"; "in"; "In"; 
  "S";
  "return";
  "if";
  "bool";
  "prod";
  "at";
  "()"; "tt"; 
  "Import"; "Export";
  "seq"; 
  "size";
  "List"; "String"; 
  "Type"; "list"; "nat"; "int"; "rat";
  "cons"] |> StringSet.of_list

let remove_iter_from_type t =
  match t.it with
  | IterT (t', _) -> t'
  | _ -> t
let empty_name s = match s with
  | "" -> "NO_NAME"
  | _ -> s

let is_typ_quant b = match b.it with
  | TypP _ -> true
  | _ -> false

let string_of_list_prefix prefix delim str_func ls = 
  match ls with
  | [] -> ""
  | _ -> prefix ^ String.concat delim (List.map str_func ls)

let string_of_list_suffix suffix delim str_func ls =
  match ls with
  | [] -> ""
  | _ -> String.concat delim (List.map str_func ls) ^ suffix

let string_of_list prefix suffix delim str_func ls =
  match ls with
  | [] -> ""
  | _ -> prefix ^ String.concat delim (List.map str_func ls) ^ suffix

let square_parens s = "[" ^ s ^ "]"
let ssreflect_square_parens s = "[::" ^ s ^ "]"
let parens s = "(" ^ s ^ ")"
let curly_parens s = "{" ^ s ^ "}"
let comment_parens s = "(* " ^ s ^ " *)"
let line_parens spc s = "|" ^ spc ^ s ^ spc ^ "|"

let op_parens optyp s = 
  match optyp with
  | `NatT -> parens s ^ "%BN"
  | `IntT -> parens s ^ "%Z"
  | `RatT -> parens s ^ "%Q"
  | `RealT -> parens s ^ "%nat" (* TODO *)
  | _ -> parens s

let cmp_parens typ optyp s = 
  match typ.it, optyp with
  | NumT (`RatT), `BoolT -> parens s ^ "%Q" (* This is to cover the case where we want == to be Qeq instead of ssreflect's equality. *)
  | _, `NatT -> parens s ^ "%BN"
  | _, `IntT -> parens s ^ "%Z"
  | _, `RatT -> parens s ^ "%Q"
  | _, `RealT -> parens s ^ "%nat" (* TODO *)
  | _ -> parens s


let scope_nums optyp s = 
  match optyp with
  | `NatT -> s ^ "%N"
  | `IntT -> s ^ "%Z"
  | `RatT -> s ^ "%Q"
  | `RealT -> s ^ "%nat" (* TODO *)
  | _ -> s

let family_type_suffix = "entry"

let is_record_typ inst = 
  match inst.it with
  | InstD (_, _, {it = StructT _; _}) -> true
  | _ -> false

let is_variant_typ inst = 
  match inst.it with
  | InstD (_, _, {it = VariantT _; _}) -> true
  | _ -> false

let is_alias_typ inst = 
  match inst.it with
  | InstD (_, _, {it = AliasT _; _}) -> true
  | _ -> false

let is_alias_typ_def def = 
  match def.it with
  | TypD(_ , _, [{it = InstD (_, _, {it = AliasT _; _}); _}]) -> true
  | _ -> false

let check_trivial_append env typ = 
  match typ.it with
  | IterT _ -> true
  | VarT (id, _) -> 
    begin match (Il.Env.find_opt_typ env id) with
    | Some (_, [inst]) when is_record_typ inst -> true
    | _ -> false
    end
  | _ -> false

let is_inductive d = 
  match d.it with
  | RelD _ -> true
  | TypD(_, _, [inst]) when is_variant_typ inst || is_alias_typ inst -> true
  | _ -> false
    
let is_wf_lemma d = 
  match d.it with
  | RelD (id, _, _, _, _) when StringMap.mem id.it !env_ref.wf_lemma_map ->
    true
  | _ -> false

let comment_desc_def d = 
  match d.it with
  | TypD (_, _, [inst]) when is_alias_typ inst -> "Type Alias Definition"
  | TypD (_, _, [inst]) when is_variant_typ inst -> "Inductive Type Definition"
  | TypD (_, _, [inst]) when is_record_typ inst -> "Record Creation Definition"
  | TypD _ -> "Type Family Definition"
  | RecD _ -> "Mutual Recursion"
  | DecD (_, _, _, []) -> "Axiom Definition"
  | DecD _ -> "Auxiliary Definition"
  | RelD _ when is_wf_lemma d -> "Well-Formedness Lemma Definition"
  | RelD _ -> "Inductive Relations Definition"
  | HintD _ -> "Hint Definition"
  | GramD _ -> "Grammar Production Definition"

let render_unop unop = 
  match unop with
  | `NotOp   -> "negb "
  | `PlusOp  -> ""
  | `MinusOp -> "0 - "
let render_binop binop = 
  match binop with
  | `AndOp   -> " && " 
  | `OrOp    -> " || "
  | `ImplOp  -> " -> "
  | `EquivOp -> " <-> "
  | `AddOp   -> " + " 
  | `SubOp   -> " - " 
  | `MulOp   -> " * " 
  | `DivOp   -> " / "
  | `ModOp   -> " mod "
  | `PowOp   -> " ^ " 

let render_cmpop cmpop =
  match cmpop with
  | `EqOp -> " == "
  | `NeOp -> " != "
  | `LtOp -> " <? "
  | `GtOp -> " >? "
  | `LeOp -> " <=? "
  | `GeOp -> " >=? "

let is_atomid a =
  match a.it with
  | Xl.Atom.Atom _ -> true
  | _ -> false 

let render_id id = 
  match id with
  | s when StringSet.mem s reserved_ids -> "res_" ^ s
  | _ -> id

let render_atom ?(in_mixop = false) a =
  match a.it with
  | Xl.Atom.Atom a when in_mixop -> a
  | Xl.Atom.Atom a -> render_id a
  | _ -> ""

let render_mixop typ_id (m : mixop) = 
  let s = (match m with
    | Xl.Mixop.Atom a -> render_atom a
    (* | [{it = Atom a; _}] :: tail when List.for_all ((=) []) tail -> render_id a *)
    | mixop -> String.concat "" (List.map (
      fun atoms -> String.concat "" (List.filter is_atomid atoms |> List.map (render_atom ~in_mixop:true))) (Xl.Mixop.flatten mixop)
    )
  ) in
  (* HACK - should be done in improve ids *)
  match s with
  | "_" -> "mk_" ^ typ_id 
  | s when Il.Env.mem_typ !env_ref.il_env (s $ no_region) -> "mk_" ^ s
  | s -> s

let get_param_id b = 
  match b.it with
  | ExpP (id, _) | TypP id | DefP (id, _, _) | GramP (id, _, _) -> render_id id.it

let render_numtyp nt = 
  match nt with
  | `NatT -> "N"
  | `IntT -> "Z"
  | `RatT -> "Q"
  | `RealT -> "R"

let transform_case_tup e = 
  match e.it with
  | TupE exps -> exps
  | _ -> [e]

let transform_case_typ t =
  match t.it with
  | TupT typs -> List.map snd typs
  | _ -> [t]

(* A non-tuple case argument has no name in the IL. Name it after its type
   (as variables of that type are named), so that proofs destructing the
   constructor get stable hypothesis names. *)
let transform_case_args t =
  match t.it with
  | TupT typs -> typs
  | VarT (id, _) -> [("v_" ^ id.it $ t.at, t)]
  | IterT ({it = VarT (id, _); _}, Opt) -> [(id.it ^ "_opt" $ t.at, t)]
  | IterT ({it = VarT (id, _); _}, (List | List1)) -> [(id.it ^ "_lst" $ t.at, t)]
  | _ -> [("_" $ t.at, t)]

let get_type_args t = 
  match t.it with
  | VarT (_, args) -> args
  | _ -> error t.at ("Following type should be a variable type: " ^ Il.Print.string_of_typ t)

let rec render_param_type exp_type param = 
  match param.it with
  | ExpP (_, typ) -> render_type exp_type typ
  | TypP _ -> "eqType"
  | DefP (_, params, typ) -> 
    string_of_list_suffix " -> " " -> " (render_param_type exp_type) params ^ render_type exp_type typ
  | GramP _ -> comment_parens ("Unsupported param: " ^ Il.Print.string_of_param param)

and render_type exp_type typ = 
  let rt_func = render_type exp_type in
  match typ.it with
  | VarT (id, []) -> render_id id.it
  | VarT (id, args) -> parens (render_id id.it ^ " " ^ String.concat " " (List.map (render_arg exp_type) args))
  | BoolT -> "bool"
  | NumT nt -> render_numtyp nt
  | TextT -> "string"
  | TupT [] -> "unit"
  | TupT typs -> parens (String.concat " * " (List.map (fun (_, t) -> rt_func t) typs))
  | IterT (t, Opt) -> parens ("option " ^ rt_func t)
  | IterT (t, _) -> parens ("seq " ^ rt_func t)

and render_exp exp_type exp =
  let r_func = render_exp exp_type in
  match exp.it with 
  | VarE id -> render_id id.it
  | BoolE b -> string_of_bool b
  | NumE (`Nat n) -> scope_nums `NatT (Z.to_string n)
  | NumE (`Int n) -> scope_nums `IntT (Z.to_string n)
  | NumE (`Rat n) -> scope_nums `RatT (Q.to_string n)
  | NumE (`Real n) -> scope_nums `RealT (string_of_float n) (* TODO fix nums *)
  | TextE s -> "\"" ^ String.escaped s ^ "\""
  | UnE (unop, optyp, e1) -> op_parens optyp (render_unop unop ^ r_func e1)
  | BinE (binop, optyp, e1, e2) -> op_parens optyp (r_func e1 ^ render_binop binop ^ r_func e2)
  | CmpE (cmpop, optyp, e1, e2) -> cmp_parens e1.note optyp (r_func e1 ^ render_cmpop cmpop ^ r_func e2)
  | TupE [] -> "()"
  | TupE exps -> parens (String.concat ", " (List.map r_func exps))
  | ProjE (e, i) -> 
    let typs = transform_case_typ e.note in 
    let rec make_proj_chain idx len e = 
      match idx, len with
      | 0, 0 -> r_func e
      | i', n when i' >= n -> r_func e ^ ".2"
      | _ -> (make_proj_chain idx (len - 1) e) ^ ".1"
    in
    begin match typs with
    | [_] -> r_func e
    | _ -> make_proj_chain i (List.length typs - 1) e 
    end
  | CaseE (m, e, _) when exp_type = LHS -> 
    let name = Il.Print.string_of_typ_name (reduce_typ !env_ref.il_env exp.note) |> render_id in
    let exps = transform_case_tup e in
    begin match exps with
    | [] -> render_mixop name m
    | _ -> parens (render_mixop name m ^ " " ^ String.concat " " (List.map r_func exps))
    end
  | CaseE (m, e, _) -> 
    let exps = transform_case_tup e in
    let name = Il.Print.string_of_typ_name (reduce_typ !env_ref.il_env exp.note) |> render_id  in
    (* Reduce here to remove type aliasing *)
    let args = get_type_args (reduce_typ !env_ref.il_env exp.note) in
    let implicit_args = if args = [] then "" else " " ^ String.concat " " (List.init (List.length args) (fun _ -> "_")) in
    begin match exps with
    | [] -> render_mixop name m
    | _ -> parens (render_mixop name m ^ implicit_args ^ " " ^ String.concat " " (List.map r_func exps))
    end
  | UncaseE _ -> error exp.at "Encountered uncase. Run uncase-removal pass"
  | OptE (Some e) -> parens ("Some " ^ r_func e)
  | OptE None -> "None"
  | TheE e -> parens ("!" ^ parens (r_func e))
  | StrE (fields, _) -> "{| " ^ (String.concat "; " (List.map (fun (a, e) -> 
    (* let name = Il.Print.string_of_typ_name (reduce_typ !env_ref.il_env exp.note) |> render_id in *)
    render_atom a ^ " := " ^ r_func e) fields)) ^ " |}"
  | DotE (e, a) -> 
    (* let name = Il.Print.string_of_typ_name (reduce_typ !env_ref.il_env e.note) |> render_id in *)
    parens (render_atom a ^ " " ^ r_func e)
  | CompE (e1, e2) -> parens (r_func e1 ^ " @@ " ^ r_func e2)
  | ListE [] -> "[:: ]"
  | ListE exps -> ssreflect_square_parens (String.concat "; " (List.map r_func exps)) 
  | LiftE e -> parens ("option_to_list " ^ r_func e)
  | MemE (e1, e2) -> parens (r_func e1 ^ " \\in " ^ r_func e2)
  | LenE e1 -> parens (line_parens "" (r_func e1))
  | CatE ({it = ListE [e1]; _}, e2) when exp_type = LHS -> parens (r_func e1 ^ " :: " ^ r_func e2) 
  | CatE (e1, e2) -> parens (r_func e1 ^ " ++ " ^ r_func e2)
  | IdxE (e1, e2) -> parens (r_func e1 ^ square_parens (line_parens " " (r_func e2)))
  | SliceE (e1, e2, e3) -> parens ("list_slice " ^ r_func e1 ^ " " ^ r_func e2 ^ " " ^ r_func e3)
  | UpdE (e1, p, e2) -> render_path_start p e1 false e2
  | ExtE (e1, p, e2) -> render_path_start p e1 true e2
  | CallE (id, [a]) when StringSet.mem id.it !env_ref.proj_set ->
    parens (render_arg exp_type a ^ " :> " ^ (render_type exp_type exp.note))
  | CallE (id, args) -> parens (render_id id.it ^ " " ^ String.concat " " (List.map (render_arg exp_type) args))
  (* Iter handling *)
  | IterE (e, (ListN (n, Some id), [])) -> 
    parens ("mkseqN " ^ render_lambda [id.it] (r_func e) ^ " " ^ (r_func n)) 
  | IterE (e, (ListN (n, None), [])) -> parens ("list_repeat " ^ (r_func e) ^ " " ^ (r_func n)) 
  | IterE (e, (_, [])) -> r_func e
  | IterE (e, _) when exp_type = LHS -> r_func e
  | IterE (e, (iter, iter_quants)) ->
    let quants = List.map (fun (id, e) -> parens (render_id id.it  ^ " : " ^ render_type exp_type (remove_iter_from_type e.note))) iter_quants in
    let iter_exps = List.map snd iter_quants in 
    let n = List.length iter_quants - 1 in
    let lst = if iter = Opt then iter_exp_opt_funcs else iter_exp_lst_funcs in
    let pred_name = match (List.nth_opt lst n) with 
    | Some s -> s
    | None -> error exp.at "Iteration exceeded the supported amount for rocq translation"
    in 
    parens (pred_name ^ " " ^ render_lambda quants (r_func e) ^ " " ^ 
    String.concat " " (List.map (render_exp exp_type) iter_exps))
  | CvtE (e1, _nt1, nt2) -> parens (r_func e1 ^ " : " ^ render_numtyp nt2)
  | SubE _ -> error exp.at "Encountered subtype expression. Please run sub pass"
  | IfE (e1, e2, e3) -> parens ("if " ^ r_func e1 ^ " then " ^ r_func e2 ^ " else " ^ r_func e3)

and render_arg exp_type a = 
  match a.it with 
  | ExpA e -> render_exp exp_type e
  | TypA t -> render_type exp_type t
  | DefA id -> render_id id.it 
  | _ -> comment_parens ("Unsupported arg: " ^ Il.Print.string_of_arg a)

and render_quant exp_type b =
  match b.it with
  | ExpP (id, typ) -> parens (render_id id.it  ^ " : " ^ render_type exp_type typ)
  | TypP id -> parens (render_id id.it  ^ " : Type")
  | DefP (id, params, typ) -> 
    parens (render_id id.it  ^ " : " ^ 
    string_of_list_suffix " -> " " -> " (render_param_type exp_type) params ^
    render_type exp_type typ)
  | GramP _ -> comment_parens ("Unsupported quant: " ^ Il.Print.string_of_quant b)

and render_param exp_type param = 
  parens (get_param_id param ^ " : " ^ render_param_type exp_type param)

(* PATH Functions *)
and transform_list_path (p : path) = 
  match p.it with   
  | RootP -> []
  | IdxP (p', _) | SliceP (p', _, _) | DotP (p', _) when p'.it = RootP -> []
  | IdxP (p', _) | SliceP (p', _, _) | DotP (p', _) -> p' :: transform_list_path p'

and render_lambda quants text =
  parens ("fun " ^ String.concat " " quants ^ " => " ^ text)

and render_path_start (p : path) start_exp is_extend end_exp = 
  let paths = List.rev (p :: transform_list_path p) in
  (render_path paths (start_exp.note) p.at 0 (Some start_exp) is_extend end_exp)

and render_path (paths : path list) typ at n name is_extend end_exp = 
  let render_record_update t1 t2 t3 =
    parens (t1 ^ " <| " ^ t2 ^ " := " ^ t3 ^ " |>")
  in
  let r_func_e = render_exp RHS in
  let is_dot p = (match p.it with
    | DotP _ -> true
    | _ -> false 
  ) in
  let list_name num = (match name with
    | Some exp -> exp
    | None -> VarE ((var_prefix ^ string_of_int num) $ no_region) $$ no_region % typ
  ) in
  let new_name_typ = remove_iter_from_type (list_name n).note in
  let new_name = var_prefix ^ string_of_int (n + 1) in 
  match paths with
  (* End logic for extend *)
  | [{it = IdxP (_, e); _}] when is_extend -> 
    let extend_term = parens (new_name ^ " ++ " ^ r_func_e end_exp) in
    let quant = render_quant RHS (ExpP (new_name $ no_region, new_name_typ) $ no_region) in
    parens ("list_update_func " ^ r_func_e (list_name n) ^ " " ^ r_func_e e ^ render_lambda [quant] extend_term)
  | [{it = DotP (_p, a); _}] when is_extend -> 
    (* let name = Il.Print.string_of_typ_name (reduce_typ !env_ref.il_env p.note) |> render_id in *)
    let projection_term = parens (render_atom a ^ " " ^ r_func_e (list_name n)) in
    let extend_term = parens (projection_term ^ " ++ " ^ r_func_e end_exp) in
    render_record_update (r_func_e (list_name n)) (render_atom a) extend_term
  | [{it = SliceP (_, e1, e2); _}] when is_extend -> 
    let extend_term = parens (new_name ^ " ++ " ^ r_func_e end_exp) in
    let quant = render_quant RHS (ExpP (new_name $ no_region, new_name_typ) $ no_region) in
    parens ("list_slice_update " ^ r_func_e (list_name n) ^ " " ^ r_func_e e1 ^ " " ^ r_func_e e2 ^ " " ^ render_lambda [quant] extend_term)
  (* End logic for update *)
  | [{it = IdxP (_, e); _}] -> 
    let quant = render_quant RHS (ExpP ("_" $ no_region, new_name_typ) $ no_region) in
    parens ("list_update_func " ^ r_func_e (list_name n) ^ " " ^ r_func_e e ^ " " ^ render_lambda [quant] (r_func_e end_exp))
  | [{it = DotP (_p, a); _}] ->
    (* let name = Il.Print.string_of_typ_name (reduce_typ !env_ref.il_env p.note) |> render_id in *)
    render_record_update (r_func_e (list_name n)) (render_atom a) (r_func_e end_exp)
  | [{it = SliceP (_, e1, e2); _}] -> 
    parens ("list_slice_update " ^ r_func_e (list_name n) ^ " " ^ r_func_e e1 ^ " " ^ r_func_e e2 ^ " " ^ r_func_e end_exp)
  (* Middle logic *)
  | {it = IdxP (_, e); note; _} :: ps -> 
    let path_term = render_path ps note at (n + 1) None is_extend end_exp in
    let new_name = var_prefix ^ string_of_int (n + 1) in 
    let quant = render_quant RHS (ExpP (new_name $ no_region, new_name_typ) $ no_region) in
    parens ("list_update_func " ^ r_func_e (list_name n) ^ " " ^ r_func_e e ^ " " ^ render_lambda [quant] path_term)
  | ({it = DotP _; note; _} as p) :: ps -> 
    let (dot_paths, ps') = list_split is_dot (p :: ps) in
    let (end_name, end_atom, dot_paths') = match List.rev dot_paths with
      | {it = DotP (_p, a'); _} :: ds -> 
        (* let name = Il.Print.string_of_typ_name (reduce_typ !env_ref.il_env p.note) |> render_id in *)
        (render_atom a', a', ds)
      | _ -> assert false (* Impossible since it has p *)
    in
    let projection_term = List.fold_right (fun p acc -> 
      match p.it with
      | DotP (_, a') -> 
        DotE (acc, a') $$ no_region % p.note
      | _ -> error at "Should be a record access" (* Should not happen *)
    )  dot_paths' (list_name n) in
    let update_fields = String.concat ";" (List.map (fun p -> 
      match p.it with
      | DotP (_p', a) -> 
        (* let name = Il.Print.string_of_typ_name (reduce_typ !env_ref.il_env p'.note) |> render_id in *)
        render_atom a
      | _ -> error at "Should be a record access" 
    ) dot_paths) in
    let new_term = parens (end_name ^ " " ^ r_func_e projection_term) in
    let new_exp = DotE (projection_term, end_atom) $$ no_region % note in 
    if ps' = [] 
      then (
        let final_term = if is_extend then parens (new_term ^ " ++ " ^ r_func_e end_exp) else r_func_e end_exp in
        render_record_update (r_func_e (list_name n)) update_fields final_term
      )
      else (
        let path_term = render_path ps' note at n (Some new_exp) is_extend end_exp in
        render_record_update (r_func_e (list_name n)) update_fields path_term
      )
  | ({it = SliceP (_, _e1, _e2); _} as p) :: _ps ->
    (* TODO - this is not entirely correct. Still unsure how to implement this as a term *)
    (* let new_typ = transform_type' NORMAL note in
    let path_term = render_path ps new_typ at (n + 1) None is_extend end_exp $@ transform_type' NORMAL note in
    let new_name = var_prefix ^ string_of_int (n + 1) in
    let lambda_typ = T_arrowtype [new_name_typ; new_typ] in
    T_app (T_exp_basic T_sliceupdate $@ anytype',
      [list_name n; transform_exp NORMAL e1; transform_exp NORMAL e2; T_lambda ([(new_name, new_name_typ)], path_term) $@ lambda_typ]) *)
    comment_parens (Il.Print.string_of_path p)
  (* Catch all error if we encounter empty list or RootP *)
  | _ -> error at "Paths should not be empty"

and render_quants (quants : quant list) = 
  string_of_list_prefix " " " " (render_quant RHS) quants

let render_quants_ids (quants : quant list) = 
  string_of_list_prefix " " " " get_param_id quants

let render_match_quanters params =
  String.concat ", " (List.map get_param_id params)

let render_params params = 
  string_of_list_prefix " " " " (render_param RHS) params

let render_match_args args =
  string_of_list_prefix " " ", " (render_arg LHS) args

(* Type parameters take a decider argument, so that nested occurrences inside
   mutually recursive types can be decided by the recursive call *)
let render_eq_dec_quant q = 
  match q.it with
  | TypP id -> 
    let id' = render_id id.it in 
    parens (id' ^ " : Type") ^ " " ^ parens (id' ^ "_eq_dec : forall (x y : " ^ id' ^ "), {x = y} + {x <> y}")
  | _ -> render_quant RHS q

(* The eqType instance of a type parameter provides its decider *)
let render_eq_dec_arg q = 
  match q.it with
  | TypP id -> render_id id.it ^ " " ^ parens ("@eq_comparable " ^ render_id id.it)
  | _ -> get_param_id q

let string_of_eq_dec_header id quants = 
  let id' = render_id id in 
  id' ^ "_eq_dec" ^ string_of_list_prefix " " " " render_eq_dec_quant quants ^ 
  " (v1 v2 : " ^ id' ^ render_quants_ids quants ^ ")"

let string_of_eq_dec_proof (cant_do_equality : bool) tactic =
  let proof = if cant_do_equality then "Admitted" else tactic ^ ". Defined" in
  "Proof. " ^ proof ^ ".\n\n"

let string_of_eqtype_instance id (quants : quant list) = 
  (* Type parameters are quantified as eqTypes *)
  let quanters = render_params quants in 
  let quanter_ids = render_quants_ids quants in
  let id' = render_id id in 
  let eq_dec_app = id' ^ "_eq_dec" ^ string_of_list_prefix " " " " render_eq_dec_arg quants in
  "Definition " ^ id' ^ "_eqb" ^ quanters ^ " (v1 v2 : " ^ id' ^ quanter_ids ^ ") : bool :=\n" ^
  "\tis_left" ^ parens (eq_dec_app ^ " v1 v2") ^ ".\n" ^  
  "Definition eq" ^ id' ^ "P" ^ quanters ^ " : Equality.axiom " ^ parens (id' ^ "_eqb" ^ quanter_ids) ^ " :=\n" ^
  "\teq_dec_Equality_axiom " ^ parens (id' ^ quanter_ids) ^ " " ^ parens eq_dec_app ^ ".\n\n" ^
  "HB.instance Definition _" ^ quanters ^ " := hasDecEq.Build " ^ parens (id' ^ quanter_ids) ^ " " ^ parens ("eq" ^ id' ^ "P" ^ quanter_ids) ^ ".\n" ^
  "Hint Resolve " ^ id' ^ "_eq_dec : eq_dec_db" 

let fixme_eq_dec cant_do_equality = 
  if cant_do_equality then comment_parens "FIXME - No clear way to do decidable equality" ^ "\n" else ""

(* Decidable equality proof for a group of mutually recursive types, 
   proven together so that nested occurrences can use the recursive calls *)
let string_of_mutual_eqtype_proof (cant_do_equality: bool) (typs : (string * quant list) list) =
  let tactic = (if List.length typs > 1 then "all: " else "") ^ "decide equality; do ? decidable_equality_step" in
  fixme_eq_dec cant_do_equality ^ 
  "Fixpoint " ^ String.concat "\n\nwith " (List.map (fun (id, quants) -> 
    string_of_eq_dec_header id quants ^ " {struct v1} :\n" ^
    "  {v1 = v2} + {v1 <> v2}") typs) ^ ".\n" ^ 
  string_of_eq_dec_proof cant_do_equality tactic ^
  String.concat ".\n\n" (List.map (fun (id, quants) -> string_of_eqtype_instance id quants) typs)

let string_of_eqtype_proof recursive (cant_do_equality: bool) id (quants : quant list) =
  (* Decidable equality proof *)
  (* e.g.
    Definition functype_eq_dec : forall (tf1 tf2 : functype),
      {tf1 = tf2} + {tf1 <> tf2}.
    Proof. decidable_equality. Defined.
    Definition functype_eqb v1 v2 : bool := functype_eq_dec v1 v2.
    Definition eqfunctypeP : Equality.axiom functype_eqb :=
      eq_dec_Equality_axiom functype functype_eq_dec.

    HB.instance Definition _ := hasDecEq.Build (functype) (eqfunctypeP).
    *)
  if recursive then string_of_mutual_eqtype_proof cant_do_equality [(id, quants)] else
  fixme_eq_dec cant_do_equality ^ 
  "Definition " ^ render_id id ^ "_eq_dec : forall" ^ string_of_list_prefix " " " " render_eq_dec_quant quants ^ 
  " (v1 v2 : " ^ render_id id ^ render_quants_ids quants ^ "),\n" ^
  "  {v1 = v2} + {v1 <> v2}.\n" ^
  string_of_eq_dec_proof cant_do_equality "do ? decidable_equality_step" ^ 
  string_of_eqtype_instance id quants

let string_of_relation_args typ = 
  string_of_list "" " -> " " -> " (render_type REL) (transform_case_typ typ)
  
let rec render_prem prem =
  let r_func = render_prem in 
  match prem.it with
  | IfPr exp -> render_exp REL exp
  | RulePr (id, args, _m, exp) -> parens (render_id id.it ^ string_of_list_prefix " " " " (render_arg REL) args ^ 
    string_of_list_prefix " " " " (render_exp REL) (transform_case_tup exp))
  | NegPr p -> parens ("~" ^ r_func p)
  | ElsePr -> "True " ^ comment_parens ("Unsupported premise: otherwise") (* Will be removed by an else pass *)
  | IterPr (p, (ListN (e, Some i), [])) ->
    let pred_name = "holds_upto" in
    pred_name ^ " " ^ render_lambda [i.it] (r_func p) ^ " " ^ (render_exp REL e)
  | IterPr (p, (_, [])) -> r_func p
  | IterPr (p, (ListN (_, Some i), ps)) ->
    let quants = List.map (fun (id, e) -> parens (render_id id.it ^ " : " ^ render_type REL (remove_iter_from_type e.note))) ps in
    let iter_exps = List.map snd ps in 
    let n = List.length ps - 1 in
    let pred_name = match (List.nth_opt sup_iter_prem_rels_list n) with 
    | Some s -> s
    | None -> error prem.at "Iteration exceeded the supported amount for rocq translation"
    in 
    pred_name ^ " " ^ render_lambda (i.it :: quants) (r_func p) ^ " " ^ 
    String.concat " " (List.map (render_exp REL) iter_exps)
  | IterPr (p, (iter, ps)) -> 
    let option_conversion s = if iter = Opt then parens ("option_to_list " ^ s) else s in
    let quants = List.map (fun (id, e) -> parens (render_id id.it ^ " : " ^ render_type REL (remove_iter_from_type e.note))) ps in
    let iter_exps = List.map snd ps in 
    let n = List.length ps - 1 in
    let pred_name = match (List.nth_opt iter_prem_rels_list n) with 
    | Some s -> s
    | None -> error prem.at "Iteration exceeded the supported amount for rocq translation"
    in 
    pred_name ^ " " ^ render_lambda quants (r_func p) ^ " " ^ 
    String.concat " " (List.map (render_exp REL) iter_exps |> List.map option_conversion)
  | LetPr (_, e1, e2) -> 
    "let " ^ render_exp LHS e1 ^ " := " ^ render_exp RHS e2 ^ " in "
 
let render_typealias id quants typ = 
  "Definition " ^ id ^ render_quants quants ^ " : Type := " ^ render_type RHS typ

let render_record recursive id quants fields = 
  let constructor_name = "MK" ^ id in
  let inhabitance_quanters = render_quants quants in 
  let quanters = render_quants_ids quants in 

  (* Standard Record definition *)
  "Record " ^ id ^ inhabitance_quanters ^ " := " ^ constructor_name ^ "\n{\t" ^ 
  String.concat "\n;\t" (List.map (fun (a, (typ, _, _), _) -> 
    render_atom a ^ " : " ^ render_type RHS typ) fields) ^ "\n}.\n\n" ^

  (* Inhabitance proof for default values *)
  "Global Instance Inhabited_" ^ id ^ inhabitance_quanters ^ " : Inhabited " ^ parens (id ^ quanters) ^ " := \n" ^
  "{default_val := {|\n\t" ^
      String.concat ";\n\t" (List.map (fun (a, _, _) -> 
        render_atom a  ^ " := default_val") fields) ^ "|} }.\n\n" ^

  (* Append instance *)
  "Definition _append_" ^ id ^ inhabitance_quanters ^ " (arg1 arg2 : " ^ parens (id ^ quanters) ^ ") :=\n" ^ 
  "{|\n\t" ^ String.concat "\t" ((List.map (fun (a, (t, _, _), _) ->
    let record_id' = render_atom a in
    if (check_trivial_append !env_ref.il_env t) 
    then record_id' ^ " := " ^ "arg1.(" ^ record_id' ^ ") @@ arg2.(" ^ record_id' ^ ");\n" 
    else record_id' ^ " := " ^ "arg1.(" ^ record_id' ^ "); " ^ comment_parens "FIXME - Non-trivial append" ^ "\n" 
  )) fields) ^ "|}.\n\n" ^ 
  "Global Instance Append_" ^ id ^ " : Append " ^ id ^ " := { _append arg1 arg2 := _append_" ^ id ^ " arg1 arg2 }.\n\n" ^

  (* Setter proof *)
  "#[export] Instance eta__" ^ id ^ " : Settable _ := settable! " ^ constructor_name ^ " <" ^ 
  String.concat ";" (List.map (fun (a, _, _) -> render_atom a) fields) ^ ">"
  ^ ".\n\n" ^ string_of_eqtype_proof recursive false id [] 

let rec has_typ id t =
  match t.it with
  | VarT (id', _) -> id'.it = id
  | IterT (t', _) ->  has_typ id t'
  | TupT pairs -> List.exists (fun (_, t') -> has_typ id t') pairs
  | _ -> false

let inhabitance_proof id quants cases = 
  (* Inhabitance proof for default values *)
  let inhabitance_quanters = render_quants quants in 
  let quanters = render_quants_ids quants in 
  "Global Instance Inhabited__" ^ id ^ inhabitance_quanters ^ " : Inhabited " ^ parens (id ^ quanters) ^
  let rec render_proof cs = 
    (match cs with
      | [] -> "(* FIXME: no inhabitant found! *) .\n" ^
              "\tAdmitted"
      | (m, (t, _, _), _) :: ts -> 
        let typs = transform_case_typ t in
        if (List.exists (has_typ id) typs) then render_proof ts else 
        " := { default_val := " ^ render_mixop id m ^ quanters ^ 
        string_of_list_prefix " " " " (fun _ -> "default_val" ) (transform_case_typ t) ^ " }")
  in
  render_proof cases 

let render_coercion (base_typ_id, typ_params) coerc_typ_id proj_func_id = 
  "Global Instance " ^ proj_func_id ^ "_coercion" ^ render_params typ_params ^ " : Coercion " ^ base_typ_id ^ " " ^ coerc_typ_id ^ " := { coerce := " ^ proj_func_id ^ 
  string_of_list_prefix " " " " get_param_id typ_params ^ " }" 

let cant_do_equality cases = 
  (List.exists (fun (_, (_, quants', _), _) -> List.exists is_typ_quant quants') cases)
  
let render_case_typs t = 
  let typs = transform_case_args t in
  string_of_list_prefix " " " " (fun (i, t) -> 
    parens (render_id i.it ^ " : " ^ render_type RHS t)) typs

let render_variant_typ is_recursive prefix id quants cases = 
  prefix ^ id ^ render_quants quants ^ " : Type :=\n\t" ^
  String.concat "\n\t" (List.map (fun (m, (t, _, _), _) ->
    "| " ^ render_mixop id m ^ render_case_typs t ^ " : " ^ id ^ render_quants_ids quants   
  )  cases) ^ 
  if is_recursive then "" else
  (* Inhabitance proof *)
  ".\n\n" ^ inhabitance_proof id quants cases ^
  (* Eq proof *)
  ".\n\n" ^ string_of_eqtype_proof is_recursive (cant_do_equality cases) id quants

let render_extra_clause params = 
  "|" ^ string_of_list_prefix " " ", " (fun _ -> "_") params ^ " => default_val"

let render_inh_param inhib_type_vars param = 
  match param.it with
  | TypP id when List.mem id.it inhib_type_vars -> Some ("{_ : Inhabited " ^ render_id id.it ^ "}")
  | _ -> None

let render_single_type id at params = 
  let is_typ_param p = 
    match p.it with
    | TypP _ -> true
    | _ -> false 
  in
  match List.rev params with
  | {it = ExpP (_, typ); _} :: ps when List.for_all is_typ_param ps -> (render_type RHS typ, ps)
  | _ -> error at ("Given projection function: " ^ id ^ " has invalid parameters!")

let render_wfness_func_lemma id rule is_axiom = 
  let RuleD (_, quants, _, _, prems) = rule.it in
  let forall_quantifiers = string_of_list "forall " ",\n\t" " " (render_param RHS) quants in
  let letprems, others = List.partition is_let prems in
  let string_lets = string_of_list "" "" "\n\t" render_prem letprems in
  let string_prems = string_of_list "" "" " ->\n\t" render_prem others in
  let starting_prefix = if is_axiom then "Axiom " else "Lemma " in
  starting_prefix ^ id ^ " : " ^ forall_quantifiers ^ string_lets ^ string_prems ^
  (if is_axiom then "" else ".\nProof. Admitted")

let render_function_def prefix id at params r_typ clauses = 
  (* let has_typ_fam = List.length params > 1 && List.exists is_type_family_param params in *)
  let is_proj_func = StringSet.mem id !env_ref.proj_set in
  let base_list_collector = base_collector [] (@) in
  let c = { base_list_collector with collect_exp = needs_inh_class; collect_path = needs_inh_class_path } in
  let inhabited_typ_vars = List.concat_map (fun clause -> 
    let DefD (_, _, exp, prems) = clause.it in 
    collect_exp c exp @ List.concat_map (collect_prem c) prems 
  ) clauses in
  let extra_params = List.filter_map (render_inh_param inhabited_typ_vars) params in
  let e_params_render = if extra_params = [] then "" else " " ^ String.concat " " extra_params in
  prefix ^ id ^ render_params params ^ e_params_render ^ " : " ^ render_type RHS r_typ ^ " :=\n" ^
  "\tmatch " ^ render_match_quanters params ^ " return " ^ render_type RHS r_typ ^ " with\n\t\t" ^
  String.concat "\n\t\t" (List.map (fun clause -> match clause.it with
    | DefD (_, args, exp, prems) ->
    let (let_prems, others) = List.partition is_let prems in
    assert (List.for_all (fun o -> o.it = ElsePr) others); 
    let string_of_let = string_of_list "\n\t\t\t" "\n\t\t\t" "\n\t\t\t" render_prem let_prems in 
    "|" ^ render_match_args args ^ " => " ^ string_of_let ^ render_exp RHS exp) clauses
  ) ^
  "\n\tend" ^
  if is_proj_func 
  then 
    ".\n\n" ^ 
    render_coercion (render_single_type id at params) (render_type RHS r_typ) id 
  else ""

let render_relation prefix id typ rules = 
  prefix ^ id ^ " : " ^ string_of_relation_args typ ^ "Prop :=\n\t" ^
  String.concat "\n\t" (List.map (fun rule -> match rule.it with
    | RuleD (rule_id, quants, _, exp, prems) ->
      let letprems, others = List.partition is_let prems in
      let string_lets = string_of_list "\n\t\t" "" "\n\t\t" render_prem letprems in
      let string_prems = string_of_list "\n\t\t" " ->\n\t\t" " ->\n\t\t" (render_prem) others in
      let forall_quantifiers = string_of_list "forall " ", " " " (render_quant REL) quants in
      "| " ^ render_id (rule_id.it) ^ " : " ^ forall_quantifiers ^ string_lets ^ string_prems ^ render_id id ^ " " ^ String.concat " " (List.map (render_exp REL) (transform_case_tup exp))
  ) rules)

let render_axiom prefix id params r_typ =
  prefix ^ id ^ " : " ^ string_of_list "forall " ", " " " (render_param RHS) params ^ render_type RHS r_typ

let render_rel_axiom prefix id typ =
  prefix ^ id ^ " : " ^ string_of_relation_args typ ^ "Prop"

let render_global_declaration id typ exp = 
  "Definition " ^ id ^ " : " ^ render_type RHS typ ^ " := " ^ render_exp RHS exp

let get_variant_typ def = 
  match def.it with
  | TypD (id, _, [{it = InstD (quants, _, {it = VariantT typcases; _}); _}]) -> Some (id.it, quants, typcases)
  | _ -> None

(* Inhabitance proofs and a single mutual decidable equality proof for all variant types *)
let render_extra_info defs = 
  match List.filter_map get_variant_typ defs with
  | [] -> None
  | typs -> 
    Some (String.concat ".\n\n" (List.map (fun (id, quants, typcases) -> inhabitance_proof id quants typcases) typs) ^ ".\n\n" ^
    string_of_mutual_eqtype_proof 
      (List.exists (fun (_, _, typcases) -> cant_do_equality typcases) typs) 
      (List.map (fun (id, quants, _) -> (id, quants)) typs))

let has_prems c = 
  let only_otherwise_or_let prems =
    match prems with
    | [{it = ElsePr; _}] -> true
    | prems when List.for_all is_let prems -> true
    | _ -> false
  in
  match c.it with
  | DefD (_, _, _, prems) -> prems <> [] && not (only_otherwise_or_let prems)

let start_prefix def = 
  match def.it with
  | _ when is_wf_lemma def -> ""
  | _ when is_inductive def -> "Inductive "
  | DecD (_, _, _, []) -> "Axiom "
  | DecD (_, _, _, clauses)  when List.exists has_prems clauses -> "Axiom "
  | DecD _ -> "Fixpoint "
  | TypD (_, _, [inst]) when is_record_typ inst -> "Record "
  | _ -> ""

(* TODO - revise mutual recursion with other defs such as records and axioms *)
let rec string_of_def has_endline recursive def = 
  let end_newline = if has_endline then ".\n\n" else "" in 
  let start = if recursive then "" else comment_parens (comment_desc_def def ^ " at: " ^ Util.Source.string_of_region def.at) ^ "\n" in
  match def.it with
  | TypD (id, _, [{it = InstD (quants, _, {it = AliasT typ; _}); _}]) -> 
    if recursive then "" else 
    start ^ render_typealias (render_id id.it) quants typ ^ end_newline
  | TypD (id, _, [{it = InstD (quants, _, {it = StructT typfields; _}); _}])-> 
    start ^ render_record recursive (render_id id.it) quants typfields ^ end_newline
  | TypD (id, _, [{it = InstD (quants, _, {it = VariantT typcases; _}); _}]) -> 
    let prefix = if recursive then "" else "Inductive " in
    start ^ render_variant_typ recursive prefix (render_id id.it) quants typcases ^ end_newline
  | DecD (id, [], typ, [{it = DefD ([], [], exp, _); _}]) -> 
    start ^ render_global_declaration (render_id id.it) typ exp ^ end_newline
  | DecD (id, params, typ, []) -> 
    let prefix = if recursive then "" else "Axiom " in
    start ^ render_axiom prefix (render_id id.it) params typ ^ end_newline
  | DecD (id, params, typ, clauses) when List.exists has_prems clauses ->
    let prefix = if recursive then "" else "Axiom " in
    start ^ render_axiom prefix (render_id id.it) params typ ^ end_newline
  | DecD (id, params, typ, clauses) -> 
    let prefix = if recursive then "" else "Definition " in
    start ^ render_function_def prefix (render_id id.it) id.at params typ clauses ^ end_newline
  | RelD (id, _, _, typ, []) -> 
    let prefix = if recursive then "" else "Axiom " in
    start ^ render_rel_axiom prefix (render_id id.it) typ ^ end_newline
  | RelD (id, _, _, _, [rule]) when is_wf_lemma def ->
    start ^ render_wfness_func_lemma id.it rule (StringMap.find id.it !env_ref.wf_lemma_map) ^ end_newline
  | RelD (id, _, _, typ, rules) -> 
    let prefix = if recursive then "" else "Inductive " in
    start ^ render_relation prefix (render_id id.it) typ rules ^ end_newline
  (* Mutual recursion - special handling for rocq *)
  | RecD defs -> start ^ (match defs with
    | [] -> ""
    | _ when List.for_all is_wf_lemma defs -> 
      String.concat "" (
        List.map (string_of_def true true) defs
      )
    | [d] -> 
      let extra_info = render_extra_info [d] in
      start_prefix d ^ 
      string_of_def false true d ^
      begin match extra_info with
      | None -> end_newline
      | Some s -> end_newline ^ s ^ end_newline
      end
    | (d :: _) -> 
      let prefix = "\n\nwith\n\n" in
      let extra_info = render_extra_info defs in
      start_prefix d ^ 
      String.concat prefix (
        List.map (string_of_def false true) defs
      ) ^ ".\n\n" ^ 
      begin match extra_info with
      | None -> ""
      | Some s -> s ^ end_newline
      end
    )
  | _ -> error def.at ("Unsupported def: " ^ Il.Print.string_of_def def)

let library_imports_string =
  "From Stdlib Require Import String List Unicode.Utf8 NArith QArith QArith.Qround.\n" ^
  "From mathcomp Require Import ssreflect eqtype ssrbool ssrfun seq.\n" ^
  "From HB Require Import structures.\n" ^
  "From RecordUpdate Require Import RecordSet.\n"

let open_scopes_string =
  "Open Scope wasm_scope.\n" ^
  "Import ListNotations.\n" ^
  "Import RecordSetNotations.\n\n"

let exported_string =
  "(* Imported Code *)\n" ^
  library_imports_string ^
  "Declare Scope wasm_scope.\n\n" ^
  "Class Inhabited (T: Type) := { default_val : T }.\n\n" ^
  "Definition lookup_total {T: Type} {_: Inhabited T} (l: seq T) (n: N) : T :=\n" ^
  "\tseq.nth default_val l (N.to_nat n).\n\n" ^
  "Definition the {T : Type} {_ : Inhabited T} (arg : option T) : T :=\n" ^
	"\tmatch arg with\n" ^
	"\t\t| None => default_val\n" ^
	"\t\t| Some v => v\n" ^
	"\tend.\n\n" ^
  "Definition list_repeat {X : Type} (x : X) (n : N) : seq X :=\n" ^
  "\tList.repeat x (N.to_nat n).\n\n" ^
  "Definition list_zipWith {X Y Z : Type} (f : X -> Y -> Z) (xs : seq X) (ys : seq Y) : seq Z :=\n" ^
  "\tseq.map (fun '(x, y) => f x y) (seq.zip xs ys).\n\n" ^
  "Definition option_zipWith {α β γ: Type} (f: α -> β -> γ) (x: option α) (y: option β): option γ := \n" ^
  "\tmatch x, y with\n" ^
  "\t\t| Some x, Some y => Some (f x y)\n" ^
  "\t\t| _, _ => None\n" ^
  "\tend.\n\n" ^
  "Fixpoint list_update {α: Type} (l: seq α) (n: N) (y: α): seq α :=\n" ^
  "\tmatch l, n with\n" ^
  "\t\t| nil, _ => nil\n" ^
  "\t\t| x :: l', N0 => y :: l'\n" ^
  "\t\t| x :: l', Npos _ => x :: list_update l' (N.pred n) y\n" ^
  "\tend.\n\n" ^
  "Definition option_append {α: Type} (x y: option α) : option α :=\n" ^
  "\tmatch x with\n" ^
  "\t\t| Some _ => x\n" ^
  "\t\t| None => y\n" ^
  "\tend.\n\n" ^
  "Definition option_map {α β : Type} (f : α -> β) (x : option α) : option β :=\n" ^
	"\tmatch x with\n" ^
	"\t\t| Some x => Some (f x)\n" ^
	"\t\t| _ => None\n" ^
	"\tend.\n\n" ^
  "Fixpoint list_update_func {α: Type} (l: seq α) (n: N) (y: α -> α): seq α :=\n" ^
	"\tmatch l, n with\n" ^
	"\t\t| nil, _ => nil\n" ^
	"\t\t| x :: l', N0 => (y x) :: l'\n" ^
	"\t\t| x :: l', Npos _ => x :: list_update_func l' (N.pred n) y\n" ^
	"\tend.\n\n" ^
  "Fixpoint list_slice {α: Type} (l: seq α) (i: N) (j: N): seq α :=\n" ^
	"\tmatch l, i, j with\n" ^
	"\t\t| nil, _, _ => nil\n" ^
	"\t\t| x :: l', N0, N0 => nil\n" ^
	"\t\t| x :: l', Npos n, N0 => nil\n" ^
	"\t\t| x :: l', N0, Npos m => x :: list_slice l' N0 (N.pred j)\n" ^
	"\t\t| x :: l', Npos n, m => list_slice l' (N.pred i) j\n" ^
	"\tend.\n\n" ^
  "Fixpoint list_slice_update {α: Type} (l: seq α) (i: N) (j: N) (update_l: seq α): seq α :=\n" ^
	"\tmatch l, i, j, update_l with\n" ^
	"\t\t| nil, _, _, _ => nil\n" ^
	"\t\t| l', _, _, nil => l'\n" ^
	"\t\t| l', N0, N0, _ => l'\n" ^
	"\t\t| l', Npos n, N0, _ => l'\n" ^
	"\t\t| x :: l', N0, Npos m, y :: u_l' => y :: list_slice_update l' N0 (N.pred j) u_l'\n" ^
	"\t\t| x :: l', Npos n, m, _ => x :: list_slice_update l' (N.pred i) j update_l\n" ^
	"\tend.\n\n" ^
  "Definition list_extend {α: Type} (l: seq α) (y: α): seq α :=\n" ^
  "\ty :: l.\n\n" ^
  "Definition option_map3 {A B C D: Type} (f: A -> B -> C -> D) (x: option A) (y: option B) (z: option C): option D :=\n" ^ 
	"\tmatch x, y, z with\n" ^
	"\t\t| Some x, Some y, Some z => Some (f x y z)\n" ^ 
	"\t\t| _, _, _ => None\n" ^
	"\tend.\n\n" ^
  "Definition list_map3 {A B C D: Type} (f : A -> B -> C -> D) (xs : seq A) (ys : seq B) (zs : seq C) : seq D :=\n" ^
	"\tseq.map (fun '(x, (y, z)) => f x y z) (seq.zip xs (seq.zip ys zs)).\n\n" ^
  "Inductive List_Forall3 {A B C: Type} (R : A -> B -> C -> Prop): seq A -> seq B -> seq C -> Prop :=\n" ^
  "\t| Forall3_nil : List_Forall3 R nil nil nil\n" ^ 
  "\t| Forall3_cons : forall x y z l l' l'',\n"^
  "\t\tR x y z -> List_Forall3 R l l' l'' -> List_Forall3 R (x :: l) (y :: l') (z :: l'').\n\n" ^
  "Inductive Foralli_help {X : Type} (f : N -> X -> Prop) : N -> list X -> Prop :=\n" ^
	"\t| Foralli_nil : forall n, Foralli_help f n nil\n" ^
	"\t| Foralli_cons : forall x l n,\n" ^
	"\tf n x -> Foralli_help f (N.succ n) l -> Foralli_help f n (x::l).\n\n" ^
  "Definition List_Foralli {X : Type} (f : N -> X -> Prop) (xs : list X) : Prop :=\n" ^ 
	"\tForalli_help f N0 xs.\n\n" ^
  "Definition iotaN (m n : N) : seq N :=\n" ^
  "\tmap N.of_nat (iota (N.to_nat m) (N.to_nat n)).\n\n" ^
  "Definition mkseqN {T : Type} (f : N -> T) (n : N) : seq T :=\n" ^
  "\tmkseq (fun i => f (N.of_nat i)) (N.to_nat n).\n\n" ^
  "Definition holds_upto (P : N -> Prop) (n : N) :=\n" ^
  "\tForall P (iotaN N0 n).\n\n" ^
  "Class Append (α: Type) := _append : α -> α -> α.\n\n" ^
  "Infix \"@@\" := _append (right associativity, at level 60) : wasm_scope.\n\n" ^
  "Global Instance Append_List_ {α: Type}: Append (seq α) := { _append l1 l2 := seq.cat l1 l2 }.\n\n" ^
  "Global Instance Append_Option {α: Type}: Append (option α) := { _append o1 o2 := option_append o1 o2 }.\n\n" ^
  "Global Instance Append_nat : Append N := { _append n1 n2 := (n1 + n2)%N}.\n\n" ^
  "Global Instance Inh_unit : Inhabited unit := { default_val := tt }.\n\n" ^
  "Global Instance Inh_nat : Inhabited N := { default_val := N0 }.\n\n" ^
  "Global Instance Inh_list {T: Type} : Inhabited (seq T) := { default_val := nil }.\n\n" ^
  "Global Instance Inh_option {T: Type} : Inhabited (option T) := { default_val := None }.\n\n" ^
  "Global Instance Inh_int : Inhabited Z := { default_val := 0%Z }.\n\n" ^
  "Global Instance Inh_rat : Inhabited Q := { default_val := 0%Q }.\n\n" ^
  "Global Instance Inh_prod {T1 T2: Type} {_: Inhabited T1} {_: Inhabited T2} : Inhabited (prod T1 T2) := { default_val := (default_val, default_val) }.\n\n" ^
  "Global Instance Inh_type : Inhabited Type := { default_val := nat }.\n\n" ^
  "Global Instance Inh_string : Inhabited string := { default_val := EmptyString }.\n\n" ^

  "Definition N_geb (x y : N) : bool := N.leb y x.\n\n" ^
  "Definition N_gtb (x y : N) : bool := N.ltb y x.\n\n" ^
  "Declare Scope binN_scope.\n" ^
  "Delimit Scope binN_scope with BN.\n" ^
  "Notation \"x + y\" := (N.add x y) : binN_scope.\n" ^
  "Notation \"x - y\" := (N.sub x y) : binN_scope.\n" ^
  "Notation \"x * y\" := (N.mul x y) : binN_scope.\n" ^
  "Notation \"x ^ y\" := (N.pow x y) : binN_scope.\n" ^
  "Infix \"mod\" := N.modulo (at level 40, no associativity) : binN_scope.\n" ^
  "Notation \"x <? y\" := (N.ltb x y) : binN_scope.\n" ^
  "Notation \"x <=? y\" := (N.leb x y) : binN_scope.\n" ^
  "Notation \"x >? y\" := (N_gtb x y) : binN_scope.\n" ^
  "Notation \"x >=? y\" := (N_geb x y) : binN_scope.\n" ^
  "Notation \"x < y\" := (N.lt x y) : binN_scope.\n" ^
  "Notation \"x <= y\" := (N.le x y) : binN_scope.\n" ^
  "Notation \"x > y\" := (N.gt x y) : binN_scope.\n" ^
  "Notation \"x >= y\" := (N.ge x y) : binN_scope.\n\n" ^
  "Definition Qge_bool (x y : Q) : bool :=\n" ^
  "\tQle_bool y x.\n\n" ^
  "Definition Qlt_bool (x y : Q) : bool :=\n" ^
  "\tnegb (Qle_bool y x).\n\n" ^
  "Definition Qgt_bool (x y : Q) : bool :=\n" ^
  "\tnegb (Qle_bool x y).\n\n" ^
  "Infix \"<=?\" := Qle_bool : Q_scope.\n\n" ^
  "Infix \">=?\" := Qge_bool : Q_scope.\n\n" ^
  "Infix \"<?\" := Qlt_bool : Q_scope.\n\n" ^
  "Infix \">?\" := Qgt_bool : Q_scope.\n\n" ^
  "Infix \"==\" := Qeq_bool (at level 70, no associativity) : Q_scope.\n\n" ^
  "Definition Qne_bool (x y : Q) : bool := negb (Qeq_bool x y).\n\n" ^
  "Infix \"!=\" := Qne_bool (at level 70, no associativity) : Q_scope.\n\n" ^
  "Definition option_to_list {T: Type} (arg : option T) : seq T :=\n" ^
	"\tmatch arg with\n" ^
	"\t\t| None => nil\n" ^
  "\t\t| Some a => a :: nil\n" ^ 
	"\tend.\n\n" ^
  "Coercion option_to_list: option >-> seq.\n\n" ^

  "Coercion Z.to_N: Z >-> N.\n\n" ^
  "Coercion Z.of_N: N >-> Z.\n\n" ^
  "Coercion QArith_base.inject_Z: Z >-> Q.\n\n" ^
  "Coercion Qfloor: Q >-> Z.\n\n" ^

  "Create HintDb eq_dec_db.\n\n" ^
  "Ltac decidable_equality_step :=\n" ^
  "  do [ by eauto with eq_dec_db | decide equality ].\n\n" ^
  "Lemma eq_dec_Equality_axiom :\n" ^
  "  forall (T : Type) (eq_dec : forall (x y : T), decidable (x = y)),\n" ^
  "  let eqb v1 v2 := is_left (eq_dec v1 v2) in Equality.axiom eqb.\n" ^
  "Proof.\n" ^
  "  move=> T eq_dec eqb x y. rewrite /eqb.\n" ^
  "  case: (eq_dec x y); by [apply: ReflectT | apply: ReflectF].\n" ^
  "Qed.\n\n" ^

  "Definition N_eq_dec : forall (v1 v2 : N),\n" ^
  "\t{v1 = v2} + {v1 <> v2}.\n" ^
  "Proof. do ? decidable_equality_step. Defined.\n\n" ^

  "Definition N_eqb (v1 v2 : N) : bool :=\n" ^
	"\tis_left(N_eq_dec v1 v2).\n" ^
  "Definition eqNP : Equality.axiom (N_eqb) :=\n" ^
	"\teq_dec_Equality_axiom (N) (N_eq_dec).\n\n" ^
  "HB.instance Definition _ := hasDecEq.Build (N) (eqNP).\n" ^
  "Hint Resolve N_eq_dec : eq_dec_db.\n\n" ^

  "Definition Z_eq_dec : forall (v1 v2 : Z),\n" ^
  "\t{v1 = v2} + {v1 <> v2}.\n" ^
  "Proof. do ? decidable_equality_step. Defined.\n\n" ^

  "Definition Z_eqb (v1 v2 : Z) : bool :=\n" ^
	"\tis_left(Z_eq_dec v1 v2).\n" ^
  "Definition eqZP : Equality.axiom (Z_eqb) :=\n" ^
	"\teq_dec_Equality_axiom (Z) (Z_eq_dec).\n\n" ^
  "HB.instance Definition _ := hasDecEq.Build (Z) (eqZP).\n" ^
  "Hint Resolve Z_eq_dec : eq_dec_db.\n\n" ^

  "Definition Q_eq_dec : forall (v1 v2 : Q),\n" ^
  "\t{v1 = v2} + {v1 <> v2}.\n" ^
  "Proof. do ? decidable_equality_step. Defined.\n\n" ^
  "Hint Resolve Q_eq_dec : eq_dec_db.\n\n" ^
  "Lemma Qeq_bool_toZ : forall (q1 q2 : Q), Qeq_bool q1 q2 = true -> Qfloor q1 = Qfloor q2.\n" ^
  "Proof. intros q1 q2 H. apply Qeq_bool_iff in H. now rewrite H. Qed.\n\n" ^
  "Lemma Qeq_bool_toN : forall (q1 q2 : Q),\n" ^
  "\tQeq_bool q1 q2 = true -> Z.to_N (Qfloor q1) = Z.to_N (Qfloor q2).\n" ^
  "Proof. intros q1 q2 H. now rewrite (Qeq_bool_toZ _ _ H). Qed.\n\n" ^
  "Lemma Forall_Qle_bool_Qeq : forall (q1 q2 : Q) (T : Type) (f : T -> Q) (l : seq T),\n" ^
  "\tQeq_bool q1 q2 = true ->\n" ^
  "\tList.Forall (fun x => Qle_bool q1 (f x) = true) l ->\n" ^
  "\tList.Forall (fun x => Qle_bool q2 (f x) = true) l.\n" ^
  "Proof.\n" ^
  "\tintros q1 q2 T f l Hq Hall.\n" ^
  "\tapply Qeq_bool_iff in Hq.\n" ^
  "\teapply List.Forall_impl; [ | exact Hall ].\n" ^
  "\tintros x Hx. apply Qle_bool_iff in Hx. apply Qle_bool_iff.\n" ^
  "\tapply (Qle_trans q2 q1 (f x)); [ | exact Hx ].\n" ^
  "\tapply Qle_lteq. right. now apply Qeq_sym.\n" ^
  "Qed.\n\n" ^
  "Class Coercion (A B : Type) := { coerce : A -> B }.\n\n" ^
  "Notation \"x ':>' B\" := (coerce (A:=_) (B:=B) x)\n" ^
  "(at level 70, right associativity).\n\n" ^
  "Definition option_coerce {A B : Type} `{Coercion A B} (a_opt : option A): option B :=\n" ^
  "\tmatch a_opt with\n" ^
  "\t\t| Some a => Some (coerce a)\n" ^
  "\t\t| None => None\n" ^
  "\tend.\n\n" ^
  "Definition list_coerce {A B : Type} `{Coercion A B} (a_list : seq A): seq B :=\n" ^
  "\t[seq (coerce a) | a <- a_list].\n\n" ^
  "Definition id_coerce {A : Type} (a : A) : A := a.\n\n" ^
  "Definition transitive_coerce {A B C : Type} `{Coercion A B} `{Coercion B C} (a : A): C :=\n" ^
	"\tcoerce (coerce a).\n\n" ^
  "Definition total_coerce {A B: Type} `{Coercion A (option B)} {_ : Inhabited B} (a : A): B :=\n" ^
	"\tthe (coerce a).\n\n" ^
  "Global Instance option_coercion (A B : Type) {_: Coercion A B}: Coercion (option A) (option B) := { coerce := option_coerce }.\n\n" ^
  "Global Instance list_coercion (A B : Type) {_: Coercion A B}: Coercion (seq A) (seq B) := { coerce := list_coerce }.\n\n" ^
  "Global Instance id_coercion (A : Type): Coercion A A := { coerce := id_coerce }.\n\n" ^
  "Global Instance transitive_coercion (A B C : Type) `{Coercion A B} `{Coercion B C}: Coercion A C := { coerce := transitive_coerce }.\n\n" ^
  "Global Instance total_coercion (A B : Type) `{Coercion A (option B)} {_ : Inhabited B}: Coercion A B := { coerce := total_coerce}.\n\n" ^
  "Notation \"| x |\" := (N.of_nat (seq.size x)) (at level 60).\n" ^
  "Notation \"!( x )\" := (the x) (at level 60).\n" ^
  "Notation \"x '[|' a '|]'\" := (lookup_total x a) (at level 10).\n\n" ^
  "Lemma eqb_eq {T : eqType} (x y : T) :\n" ^
  "\tx == y -> x = y.\n" ^
  "Proof. by move/eqP. Qed.\n\n" ^
  "Hint Resolve eqb_eq : core.\n" ^
  open_scopes_string

let rec filter_def def = 
  match def.it with
  | GramD _ | HintD _ -> None
  | RecD defs -> Some {def with it = RecD (List.filter_map filter_def defs) } 
  | _ -> Some def

let is_tf_hint h = h.hintid.it = Middlend.Typefamilyremoval.type_family_hint_id
let is_proj_hint h = h.hintid.it = Middlend.Uncaseremoval.uncase_proj_hint_id
let is_wf_hint h = h.hintid.it = Middlend.Undep.wf_hint_id
let is_wf_func_hint h = h.hintid.it = Middlend.Undep.wf_func_id
let is_wf_rel_hint h = h.hintid.it = Middlend.Undep.wf_rel_id
let axiom_hint_ids = ["builtin"; Middlend.Deftorel.axiom_hint_id]
let is_axiom_hint h = List.mem h.hintid.it axiom_hint_ids

let rec register_axioms env def =
  match def.it with
  | HintD { it = DecH (id, hints); _} when List.exists is_axiom_hint hints ->
    env.axiom_set <- StringSet.add id.it env.axiom_set
  | RecD defs -> List.iter (register_axioms env) defs
  | _ -> ()

let is_axiomatized def =
  match def.it with
  | DecD (id, _, _, _) -> StringSet.mem id.it !env_ref.axiom_set
  | _ -> false

  let rec axiomatize_def def =
  match def.it with
  | DecD (id, params, typ, _) when is_axiomatized def -> [{ def with it = DecD (id, params, typ, []) }]
  | RecD defs ->
    let axioms, rest = List.partition is_axiomatized defs in
    List.concat_map axiomatize_def axioms @
    (match List.concat_map axiomatize_def rest with
    | [] -> []
    | rest' -> [{ def with it = RecD rest' }])
  | _ -> [def]

let rec register_hints env def =
  match def.it with
  | HintD { it = TypH (id, hints); _} when List.exists is_tf_hint hints ->
    env.tf_set <- StringSet.add id.it env.tf_set
  | HintD { it = DecH (id, hints); _} when List.exists is_proj_hint hints ->
    env.proj_set <- StringSet.add id.it env.proj_set
  | HintD { it = RelH (id, hints); _} when List.exists is_wf_func_hint hints -> 
    begin match (List.find_opt is_wf_func_hint hints) with
    | Some {hintexp = { it = El.Ast.BoolE is_axiom; _}; _} ->
      env.wf_lemma_map <- StringMap.add id.it is_axiom env.wf_lemma_map
    | _ -> ()
    end 
  | HintD { it = RelH (id, hints); _} when List.exists is_wf_rel_hint hints -> 
    begin match (List.find_opt is_wf_rel_hint hints) with
    | Some {hintexp = { it = El.Ast.BoolE is_axiom; _}; _} ->
      env.wf_lemma_map <- StringMap.add id.it is_axiom env.wf_lemma_map
    | _ -> ()
    end 
  | HintD { it = RelH (rel_id, hints); _} when List.exists is_wf_hint hints ->
    begin match (List.find_opt is_wf_hint hints) with
    | Some {hintexp = { it = El.Ast.VarE (typ_id, _); _}; _} ->
      env.typ_to_wf_map <- StringMap.add typ_id.it rel_id.it env.typ_to_wf_map
    | _ -> ()
    end 
  | RecD defs -> List.iter (register_hints env) defs
  | _ -> ()
     
let rec split_wf_lemmas defs =
  List.fold_right (fun def (defs', wf_defs) ->
    match def.it with
    | RecD ds ->
      let ds', wf_ds = split_wf_lemmas ds in
      let wrap ds'' = if ds'' = [] then [] else [{def with it = RecD ds''}] in
      (wrap ds' @ defs', wrap wf_ds @ wf_defs)
    | _ when is_wf_lemma def -> (defs', def :: wf_defs)
    | _ -> (def :: defs', wf_defs)
  ) defs ([], [])

let prepare_script (il : script) =
  !env_ref.il_env <- Il.Env.env_of_script il;
  List.iter (register_hints !env_ref) il;
  List.iter (register_axioms !env_ref) il;
  let il = List.concat_map axiomatize_def il in
  let il' = Disamb.transform il in
  List.filter_map filter_def il'

let render_defs defs = String.concat "" (List.map (string_of_def true false) defs)

let string_of_script (il : script) =
  exported_string ^
  "(* Generated Code *)\n" ^
  render_defs (prepare_script il)

(* Renders the definitions and the well-formedness lemmas separately.
   The latter imports the former through main_module (qualified by namespace, if non-empty) *)
let string_of_split_script namespace main_module (il : script) =
  let defs, wf_defs = split_wf_lemmas (prepare_script il) in
  let from_namespace = if namespace = "" then "" else "From " ^ namespace ^ " " in
  (exported_string ^
  "(* Generated Code *)\n" ^
  render_defs defs,
  "(* Imported Code *)\n" ^
  library_imports_string ^
  from_namespace ^ "Require Import " ^ main_module ^ ".\n\n" ^
  open_scopes_string ^
  "(* Generated Well-Formedness Lemmas *)\n" ^
  render_defs wf_defs)