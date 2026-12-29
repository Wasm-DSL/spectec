open Util
open Source
open Il.Ast

(*

A pass that:
- Removes all definitions marked hint(ignore "<backend name 1>" "<backend name 2>" ...)
- If any remaining code references the removed definitions, throw an error. In
  this way, the user is responsible for making sure that the definitions marked
  hint(ignore "<backend name 1>" "<backend name 2>" ...) can all be removed cleanly.

*)

(* Hint a spec writer places manually on a def to mean "no backend named in the
   hint should emit anything derived from this" -- see
   middlend/handleexplicitignores.ml, which strips any def (and everything
   referencing it) carrying this hint before any other pass runs. *)
let hint_ignore = "ignore"

let error at msg = Error.error at "handle-explicit-ignores" msg

type backend =
 | Check
 | Ast
 | Latex
 | Prose
 | Splice
 | Interpreter
 | Rocq
 | Lean

let backend_of_exp (e : El.Ast.exp) : backend =
  match e.it with
  | El.Ast.TextE "check" -> Check
  | El.Ast.TextE "ast" -> Ast
  | El.Ast.TextE "latex" -> Latex
  | El.Ast.TextE "prose" -> Prose
  | El.Ast.TextE "splice" -> Splice
  | El.Ast.TextE "interpreter" -> Interpreter
  | El.Ast.TextE "rocq" -> Rocq
  | El.Ast.TextE "lean" -> Lean
  | _ -> error e.at "expected \"lean\", \"rocq\", etc in ignore hint"

let get_backends (h : hint) : backend list =
  match h.hintid.it with
  | hid when hid = hint_ignore -> 
    (
      match h.hintexp.it with
      | El.Ast.SeqE [] -> error h.hintid.at "ignore hint must name at least one backend"
      | El.Ast.SeqE es -> List.map backend_of_exp es
      | _ -> [backend_of_exp h.hintexp] (* Mainly covers expected TextE case, but also allows backend_of_exp to handle errors in case of malformed input *)
    )
  | _ -> []

(* Gather a list of every id marked with hint(ignore) that also names this
backend *)
let gather_ignored_ids (il : script) ~(b : backend option) : string list =
  match b with
  | None -> []
  | Some bb ->
    List.filter_map (fun (d : def) -> match d.it with
      | HintD { it = TypH (id, hints); _ }
      | HintD { it = RelH (id, hints); _ }
      | HintD { it = DecH (id, hints); _ }
      | HintD { it = GramH (id, hints); _ }
        ->
          let backends = List.concat_map get_backends hints in
          (
            match backends with
            | [] -> None
            | bs -> if List.mem bb bs then Some id.it else None
          )
      | _ -> None
    ) il

(* Collect all ids that are referenced in the code snippet `il`. *)
let gather_all_referenced_ids (il : script) : (string * region) list =
  let collected = ref [] in
  let module Visitor = Il.Iter.Make(struct
    include Il.Iter.Skip
    let visit_defid (id : id) = collected := (id.it, id.at) :: !collected
    let visit_relid (id : id) = collected := (id.it, id.at) :: !collected
    let visit_typid (id : id) = collected := (id.it, id.at) :: !collected
    let visit_gramid (id : id) = collected := (id.it, id.at) :: !collected
  end) in
  List.iter Visitor.def il;
  !collected

(* From a def, remove all components which are on the ignore list *)
let rec filter_def (ignored : string list) (d : def) : def option =
  match d.it with
  | TypD (id, _, _) | RelD (id, _, _, _, _) | DecD (id, _, _, _) | GramD (id, _, _, _) ->
    if List.mem id.it ignored then None else Some d
  | HintD { it = TypH (id, _); _ }
  | HintD { it = RelH (id, _); _ }
  | HintD { it = DecH (id, _); _ }
  | HintD { it = GramH (id, _); _ } ->
    if List.mem id.it ignored then None else Some d
  | HintD { it = RuleH (rel_id, _, _); _ } ->
    if List.mem rel_id.it ignored then None else Some d
  | RecD defs ->
    (match List.filter_map (filter_def ignored) defs with
     | [] -> None
     | defs' -> Some { d with it = RecD defs' })

let transform (il : script) ~(b : backend option) : script =
  let ids_to_ignore : text list = gather_ignored_ids il ~b:b in

  (* Remove all definitions for ids that should be ignored *)
  let top_level_defs_after_scrubbing_ignores : script =
    List.filter_map (filter_def ids_to_ignore) il
  in

  (*
    We've scrubbed all the DEFINITIONS for ids that should be ignored, but there
    might still be references to them in the code, so we gather all ids
    mentioned in the remaining code.
  *)
  let all_ids_referenced_in_remaining_code =
    gather_all_referenced_ids top_level_defs_after_scrubbing_ignores
  in

  (* Check that none of the remaining mentioned ids are in the ignored list. If
  so, print an informative error message. *)
  List.iter (fun id_to_ignore ->
    match List.find_opt (fun (n, _) -> n = id_to_ignore) all_ids_referenced_in_remaining_code with
    | Some (_, at) ->
      error at
        (Printf.sprintf
            "`%s` is tagged hint(ignore \"<backend name 1>\" \"<backend name 2>\" ...) but is still referenced here -- \
            remove the reference, or remove the hint"
            id_to_ignore)
    | None -> ()
  ) ids_to_ignore;

  (* Return the scrubbed code *)
  top_level_defs_after_scrubbing_ignores
