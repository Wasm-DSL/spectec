(* Configuration *)

let name = "spectec"
let version = "0.5"


(* Flags and parameters *)

type target =
 | Check
 | Ast
 | Latex
 | Prose of bool
 | Splice of Backend_splice.Config.t
 | Interpreter of string list
 | Rocq
 | Lean

type pass =
  | Sub
  | Totalize
  | Unthe
  | Sideconditions
  | TypeFamilyRemoval
  | Else
  | Undep
  | DefToRel
  | SubExpansion
  | Uncaseremoval
  | AliasDemut
  | ImproveIds
  | Ite
  | PatSimp
  | ElseSimp
  | LetIntroMech
  | DatatypeDiet
  | SinglePatternMatch
  | HandleExplicitIgnores

let _skip_passes = [ Unthe ]  (* Not clear how to extend them to indexed types *)
(*
  NB: You shouldn't rely on the ordering of this list! The only reason this is a
  list and not a set is because we want some default ordering for --all-passes
  to work for ease of testing (e.g. in test-middlend).

  Individual backends should define their orders in pass_list further below.
*)
let available_passes : pass list = [
  HandleExplicitIgnores;
  Ite;
  LetIntroMech;
  TypeFamilyRemoval;
  Undep;
  Totalize;
  Else;
  ElseSimp;
  Uncaseremoval;
  SubExpansion;
  PatSimp;
  Sub;
  Sideconditions;
  DefToRel;
  AliasDemut;
  ImproveIds;
  DatatypeDiet;
  SinglePatternMatch
]

(* Default pass sequence for a target. [needs_al] is true when AL will be
built only for printing (--print-al / --print-al-o): AL is always built
from IL with side conditions inferred, so targets without passes of their
own then run Sideconditions. *)
let pass_list ~(needs_al : bool) (backend : target) : pass list =
  match backend with
  | Rocq -> [
    HandleExplicitIgnores;
    Ite;
    LetIntroMech;
    TypeFamilyRemoval;
    Undep;
    Totalize;
    Else;
    ElseSimp;
    Uncaseremoval;
    SubExpansion;
    PatSimp;
    Sub;
    Sideconditions;
    DefToRel;
    AliasDemut;
    ImproveIds;
  ]
  | Lean -> [
    HandleExplicitIgnores;
    Ite;
    LetIntroMech;
    TypeFamilyRemoval;
    Undep;
    Totalize;
    Else;
    ElseSimp;
    Uncaseremoval;
    SubExpansion;
    PatSimp;
    Sub;
    Sideconditions;
    DefToRel;
    Sideconditions;
    AliasDemut;
    ImproveIds;
    ]
  | Prose _ | Splice _ | Interpreter _ -> [
    Sideconditions
  ]
  | Check | Ast | Latex -> if needs_al then [ Sideconditions ] else []

type file_kind =
  | Spec
  | Patch
  | Output

let ignore_backend : target -> Middlend.Handleexplicitignores.backend option = function
  | Check -> Some Middlend.Handleexplicitignores.Check
  | Ast -> Some Middlend.Handleexplicitignores.Ast
  | Latex -> Some Middlend.Handleexplicitignores.Latex
  | Prose _ -> Some Middlend.Handleexplicitignores.Prose
  | Splice _ -> Some Middlend.Handleexplicitignores.Splice
  | Interpreter _ -> Some Middlend.Handleexplicitignores.Interpreter
  | Rocq -> Some Middlend.Handleexplicitignores.Rocq
  | Lean -> Some Middlend.Handleexplicitignores.Lean

let target = ref Check
let logging = ref false    (* log execution steps *)
let in_place = ref false   (* splice patch files in place *)
let dry = ref false        (* dry run for patching *)
let warn_math = ref false  (* warn about unused or reused math splices *)
let warn_prose = ref false (* warn about unused or reused prose splices *)

let file_kind = ref Spec
let srcs = ref []    (* spec src file arguments *)
let pdsts = ref []   (* patch file arguments *)
let odsts = ref []   (* output file arguments *)

let ast_width = ref Backend_ast.Config.default.width
let latex_macros = ref false
let rocq_namespace = ref ""

let print_el = ref false
let print_elab_il = ref false
let print_final_il = ref false
let print_all_il = ref false
let print_all_il_to = ref ""
let print_al = ref false
let print_al_o = ref ""
let print_no_pos = ref false

(* let selected_passes = ref (PassSet.empty) *)
(* let enable_pass pass = selected_passes := PassSet.add pass !selected_passes *)

let sideconditions_on_defs = ref true

(* let custom_pass_sequence_str : string option ref = ref None *)
let custom_pass_sequence : pass list option ref = ref None

let print_il il =
  Printf.printf "%s\n%!" (Il.Print.string_of_script ~suppress_pos:(!print_no_pos) il)

let print_il_to pass_name pass_count il =
  let pass_name = if pass_name = "" then "elab" else pass_name in
  let pass_name = Printf.sprintf "%02d-%s" pass_count pass_name in
  if !print_all_il_to <> "" then
    let filename = Str.replace_first (Str.regexp "%s") pass_name !print_all_il_to in
    Out_channel.with_open_text filename (fun oc ->
      Out_channel.output_string oc (Il.Print.string_of_script ~suppress_pos:(!print_no_pos) il);
      Out_channel.output_string oc "\n"
    )


(* Il pass metadata *)

let pass_flag = function
  | Sub -> "sub"
  | Totalize -> "totalize"
  | Unthe -> "the-elimination"
  | Sideconditions -> "sideconditions"
  | TypeFamilyRemoval -> "typefamily-removal"
  | AliasDemut -> "alias-demut"
  | Else -> "else"
  | Undep -> "remove-indexed-types"
  | DefToRel -> "definition-to-relation"
  | SubExpansion -> "sub-expansion"
  | Uncaseremoval -> "uncase-removal"
  | ImproveIds -> "improve-ids"
  | Ite -> "ite"
  | PatSimp -> "pattern-simp"
  | ElseSimp -> "else-simplification"
  | LetIntroMech -> "let-intro-mech"
  | DatatypeDiet -> "datatype-diet"
  | SinglePatternMatch -> "single-pattern-match"
  | HandleExplicitIgnores -> "handle-explicit-ignores"

(* Construct a map from flag to pass. We don't hand-code a bidirectional map
because it's nice to have the type checker in pass_flag to guarantee that we're
covering everything in available_passes. *)
module StringMap = Map.Make(String)
let flag_to_pass : pass StringMap.t =
  List.fold_left (
    fun map pass ->
      let flag = pass_flag pass in
      assert (not (StringMap.mem flag map));
      StringMap.add flag pass map
  ) StringMap.empty available_passes

let parse_pass (s : string) : pass =
  match StringMap.find_opt s flag_to_pass with
  | Some p -> p
  | None ->
    raise (Arg.Bad (Printf.sprintf "unknown pass `%s` (expected one of: %s)" s
      (String.concat ", " (List.map fst (StringMap.bindings flag_to_pass)))))

(* let parse_custom_pass_sequence (s : string) : pass list =
  let pass_strings : string list = String.split_on_char ' ' s in
  List.map parse_pass pass_strings *)

let parse_custom_pass_sequence (s : string) : pass list =
  s
  |> String.map (function ',' | '\t' | '\n' -> ' ' | c -> c) (* trim *)
  |> String.split_on_char ' '
  |> List.filter ((<>) "") (* remove empty strings *)
  |> List.map parse_pass

let pass_desc = function
  | Sub -> "Synthesize explicit subtype coercions"
  | Totalize -> "Run function totalization"
  | Unthe -> "Eliminate the ! operator in relations"
  | Sideconditions -> "Infer side conditions"
  | TypeFamilyRemoval -> "Transform Type families into sum types"
  | Else -> "Eliminate the otherwise premise in relations"
  | Undep -> "Transform indexed types into types with well-formedness predicates"
  | DefToRel -> "Transform specific function definitions into relations"
  | SubExpansion -> "Expands subtype matching"
  | Uncaseremoval -> "Eliminate the uncase expression"
  | AliasDemut -> "Lifts type aliases out of mutual groups"
  | ImproveIds -> "Disambiguates ids used from each other"
  | Ite -> "If-then-else introduction"
  | PatSimp -> "Simplifies non-linear and definite iteration patterns"
  | ElseSimp -> "Simplifies generated otherwise relations (after else pass)"
  | LetIntroMech -> "Let Premise introduction for mechanization backends"
  | DatatypeDiet -> "Remove datatypes with over 50 constructors"
  | SinglePatternMatch -> "Remove functions that pattern-match on several arguments"
  | HandleExplicitIgnores -> "Strip defs tagged hint(ignore \"<backend name 1>\" \"<backend name 2>\" ...), and everything derived from them, before any other pass runs"

(* Doc string for --custom-pass-sequence: one line per selectable pass, in the
same (alphabetical) order as the names in parse_pass's error message. *)
let custom_pass_sequence_doc : string =
  "<p1,p2,...> Run exactly these IL passes in this order, replacing the target's defaults. Passes:"
  ^ String.concat "" (List.map (fun (flag, pass) ->
      Printf.sprintf "\n    %-24s %s" flag (pass_desc pass))
    (StringMap.bindings flag_to_pass))

let run_pass : pass -> Il.Ast.script -> Il.Ast.script = function
  | Sub -> Middlend.Sub.transform
  | Totalize -> Middlend.Totalize.transform
  | Unthe -> Middlend.Unthe.transform
  | Sideconditions -> Middlend.Sideconditions.transform ~on_defs:!sideconditions_on_defs
  | TypeFamilyRemoval -> Middlend.Typefamilyremoval.transform
  | Else -> Middlend.Else.transform
  | Undep -> Middlend.Undep.transform
  | DefToRel -> Middlend.Deftorel.transform
  | SubExpansion -> Middlend.Subexpansion.transform
  | Uncaseremoval -> Middlend.Uncaseremoval.transform
  | AliasDemut -> Middlend.AliasDemut.transform
  | ImproveIds -> Middlend.Improveids.transform
  | Ite -> Middlend.Ite.transform
  | PatSimp -> Middlend.PatSimp.transform
  | LetIntroMech -> Middlend.Letintromech.transform
  | ElseSimp -> Middlend.Elsesimp.transform
  | DatatypeDiet -> Middlend.Datatypediet.transform
  | SinglePatternMatch -> Middlend.Singlepatternmatch.transform
  | HandleExplicitIgnores -> Middlend.Handleexplicitignores.transform ~b:(ignore_backend !target)


(* Argument parsing - Specific for undep pass *)
let set_wf_state s =
  Middlend.Undep.wf_state :=
    match s with
    | "minimal" -> Middlend.Undep.WfMinimal
    | "all" -> Middlend.Undep.WfAll
    | "none" -> Middlend.Undep.WfNone
    | _ ->
        raise (Arg.Bad "wf-state must be minimal, all, or none")

(* Argument parsing *)

let banner () =
  print_endline (name ^ " " ^ version ^ " generator")

let usage = "Usage: " ^ name ^ " [option] [file ...] [-p file ...] [-o file ...]"

let cmd_error msg =
  flush_all ();
  prerr_endline (Sys.argv.(0) ^ ": " ^ msg);
  exit 2

let add_arg source =
  let args =
    match !file_kind with
    | Spec -> srcs
    | Patch -> pdsts
    | Output -> odsts
  in args := !args @ [source]

(* let pass_argspec pass : Arg.key * Arg.spec * Arg.doc =
  "--" ^ pass_flag pass, Arg.Unit (fun () -> enable_pass pass), " " ^ pass_desc pass *)

let argspec = Arg.align (
[
  "-v", Arg.Unit banner, " Show version";
  "-p", Arg.Unit (fun () -> file_kind := Patch), " Patch files";
  "-i", Arg.Set in_place, " Splice patch files in-place";
  "-d", Arg.Set dry, " Dry run (when -p) ";
  "-o", Arg.Unit (fun () -> file_kind := Output), " Output files";
  "-l", Arg.Set logging, " Log execution steps";
  "-ll", Arg.Set Backend_interpreter.Runner.logging, " Log interpreter execution";
  "-dl", Arg.String (fun s -> Util.Debug_log.(active := s :: !active)),
    " Debug-log function";
  "-w", Arg.Unit (fun () -> warn_math := true; warn_prose := true),
    " Warn about unused or multiply used splices";
  "--warn-math", Arg.Set warn_math,
    " Warn about unused or multiply used math splices";
  "--warn-prose", Arg.Set warn_prose,
    " Warn about unused or multiply used prose splices";

  "--custom-pass-sequence",
    Arg.String (fun s -> custom_pass_sequence := Some (parse_custom_pass_sequence s)),
    custom_pass_sequence_doc;

  "--check", Arg.Unit (fun () -> target := Check), " Check only (default)";
  "--ast", Arg.Unit (fun () -> target := Ast), " Generate AST";
  "--latex", Arg.Unit (fun () -> target := Latex), " Generate Latex";
  "--splice-latex", Arg.Unit (fun () -> target := Splice Backend_splice.Config.latex),
    " Splice Sphinx";
  "--splice-sphinx", Arg.Unit (fun () -> target := Splice Backend_splice.Config.sphinx),
    " Splice Sphinx";
  "--prose", Arg.Unit (fun () -> target := Prose true), " Generate prose";
  "--prose-rst", Arg.Unit (fun () -> target := Prose false), " Generate prose";
  "--interpreter", Arg.Rest_all (fun args -> target := Interpreter args),
    " Generate interpreter";
  "--rocq", Arg.Unit (fun () -> target := Rocq), " Generate Rocq Inductive Definitions (-o main.v [wf.v]: well-formedness lemmas go to wf.v, default main_wf.v)";
  "--rocq-namespace", Arg.Set_string rocq_namespace, " Logical path used by the Rocq well-formedness lemma file to import the main file";
  "--lean", Arg.Unit (fun () -> target := Lean), " Generate Lean definitions";
  "--debug", Arg.Unit (fun () -> Backend_interpreter.Debugger.debug := true),
    " Debug interpreter";
  "--unified-vars", Arg.Unit (fun () -> Il2al.Unify.rename := false),
    " Use unified variables (_u) in AL";
  "--ast-width", Arg.Set_int ast_width, " Line width for pretty-printing AST (default 80)";
  "--latex-macros", Arg.Set latex_macros, " Splice Latex with macro invocations";

  "--print-el", Arg.Set print_el, " Print EL";
  "--print-il", Arg.Set print_elab_il, " Print IL (after elaboration)";
  "--print-final-il", Arg.Set print_final_il, " Print final IL";
  "--print-all-il", Arg.Set print_all_il, " Print IL after each step";
  "--print-all-il-to", Arg.Set_string print_all_il_to, " Print IL after each step to file (with %s replaced by pass numer and name)";
  "--print-al", Arg.Set print_al, " Print al";
  "--print-al-o", Arg.Set_string print_al_o, " Print al with given name";
  "--print-il-notes", Arg.Set Il.Print.print_notes, " Print IL with type annotations";
  "--print-no-pos", Arg.Set print_no_pos, " Suppress position info in output";
  
  "--all-passes", Arg.Unit (fun () -> custom_pass_sequence := Some available_passes), " Run all passes";

  "--test-version", Arg.Int (fun i -> Backend_interpreter.Construct.version := i; Il2al.Translate.version := i), " Wasm version to assume for tests (default: 3)";
  "--wf-state", Arg.String set_wf_state, " Denotes the placement of wfness relations for the remove-indexed-types pass 
    (default: minimal):
    minimal: Places wfness premises for terms that do not appear in the conclusion
    all: Places wfness premises whenever it encounters a term that needs it
    none: Does not place any wfness premises";
  "-help", Arg.Unit ignore, "";
  "--help", Arg.Unit ignore, "";
])


(* Main *)

let log s = if !logging then Printf.printf "== %s\n%!" s

let () =
  Printexc.record_backtrace true;
  let last_pass = ref "" in
  let pass_count = ref 0 in
  try
    Arg.parse argspec add_arg usage;
    log "Parsing...";
    let el = List.concat_map Frontend.Parse.parse_file !srcs in
    if !print_el then
      Printf.printf "%s\n%!" (El.Print.string_of_script el);
    log "Elaboration...";
    let il, elab_env = Frontend.Elab.elab el in
    if !print_elab_il || !print_all_il then print_il il;
    print_il_to !last_pass !pass_count il;
    log "IL Validation...";
    Il.Valid.valid il;

    let passes : pass list = match !custom_pass_sequence with
    | None -> pass_list ~needs_al:(!print_al || !print_al_o <> "") !target
    | Some ps -> ps
    in

    let il =
      List.fold_left (fun il pass ->
        last_pass := pass_flag pass;
        pass_count := !pass_count + 1;
        log ("Running pass " ^ pass_flag pass ^ "...");
        let il = run_pass pass il in
        if !print_all_il then print_il il;
        print_il_to !last_pass !pass_count il;
        log ("IL Validation after pass " ^ pass_flag pass ^ "...");
        Il.Valid.valid il;
        il
      ) il passes
    in
    last_pass := "";

    if !print_final_il && not !print_all_il then print_il il;

    let al =
      if not !print_al && !print_al_o = "" && (!target = Check || !target = Ast || !target = Latex || !target = Rocq || !target = Lean) then []
      else (
        log "Translating to AL...";
        let interp = match !target with
        | Interpreter _ -> true
        | _ -> false in
        Il2al.Translate.translate il interp @ Il2al.Manual.manual_algos
      )
    in

    let match_algo_name algo_name al_elt =
      algo_name = "" ||
      (match al_elt.Util.Source.it with
      | Al.Ast.RuleA (m, _, _, _) ->
        Al.Print.string_of_mixop m = String.uppercase_ascii algo_name
      | Al.Ast.FuncA (id , _, _) ->
        id = String.lowercase_ascii algo_name)
    in

    if !print_al then
      Printf.printf "%s\n%!"
        (List.map Al.Print.string_of_algorithm al |> String.concat "\n")
    else if !print_al_o <> "" then
      Printf.printf "%s\n%!"
        (List.filter (match_algo_name !print_al_o) al |> List.map Al.Print.string_of_algorithm |> String.concat "\n");

    (* WIP
    log "AL Validation...";
    Al.Valid.valid al;
    *)

    (match !target with
    | Check -> ()

    | Ast ->
      log "AST Generation...";
      let config = Backend_ast.Config.{width = !ast_width} in
      (match !odsts with
      | [] ->
        Backend_ast.Print.output_script stdout config il;
        print_endline ""
      | [odst] ->
        Out_channel.with_open_text odst (fun oc ->
          Backend_ast.Print.output_script oc config il;
          Out_channel.output_string oc "\n"
        )
      | _ -> cmd_error "too many output file names"
      )

    | Latex ->
      log "Latex Generation...";
      let config =
        Backend_latex.Config.{default with macros_for_ids = !latex_macros} in
      (match !odsts with
      | [] -> print_endline (Backend_latex.Gen.gen_string config el)
      | [odst] -> Backend_latex.Gen.gen_file config odst el
      | _ -> cmd_error "too many output file names"
      )

    | Prose as_plaintext ->
      log "Prose Generation...";
      let config_latex = Backend_latex.Config.default in
      let config_prose = Backend_prose.Config.{panic_on_error = false} in
      (match !odsts with
      | [] ->
          if as_plaintext then
            Backend_prose.Gen.gen_prose el il al
            |> Backend_prose.Print.string_of_prose
            |> print_endline
          else
            print_endline (Backend_prose.Gen.gen_string config_latex config_prose el il al)
      | [odst] ->
          if as_plaintext then
            Backend_prose.Gen.gen_prose el il al
            |> Backend_prose.Print.file_of_prose odst
          else
            Backend_prose.Gen.gen_file config_latex config_prose odst el il al
      | _ -> cmd_error "too many output file names"
      )

    | Splice config ->
      if !in_place then
        odsts := !pdsts
      else
      (
        match !odsts with
        | [] -> odsts := List.map (Fun.const "") !pdsts
        | [odst] when Sys.file_exists odst && Sys.is_directory odst ->
          odsts := List.map (fun pdst -> Filename.concat odst pdst) !pdsts
        | _ when List.length !odsts = List.length !pdsts -> ()
        | _ -> cmd_error "inconsistent number of input and output file names"
      );
      log "Prose Generation...";
      let prose = Backend_prose.Gen.gen_prose el il al in
      log "Splicing...";
      let config' =
        Backend_splice.Config.{config with latex = Backend_latex.Config.{config.latex with
          macros_for_ids = !latex_macros
        }}
      in
      let env = Backend_splice.Splice.(env config' !pdsts !odsts elab_env el prose) in
      List.iter2 (Backend_splice.Splice.splice_file ~dry:!dry env) !pdsts !odsts;
      if !warn_math then Backend_splice.Splice.warn_math env;
      if !warn_prose then Backend_splice.Splice.warn_prose env;

    | Interpreter args ->
      log "Initializing interpreter...";
      Backend_interpreter.Ds.init al;
      log "Interpreting...";
      Backend_interpreter.Runner.run args
    | Rocq ->
      log "Rocq Generation...";
      (match !odsts with
      | [] -> print_endline (Backend_rocq.Print.string_of_script il)
      | [odst] | [odst; _] ->
        let wf_odst = match !odsts with
          | [_; wf_odst] -> wf_odst
          | _ -> Filename.remove_extension odst ^ "_wf.v"
        in
        let main_module = Filename.(remove_extension (basename odst)) in
        let coq_code, wf_code = Backend_rocq.Print.string_of_split_script !rocq_namespace main_module il in
        let write_file file code =
          let oc = Out_channel.open_text file in
          Fun.protect (fun () -> Out_channel.output_string oc code)
            ~finally:(fun () -> Out_channel.close oc)
        in
        write_file odst coq_code;
        write_file wf_odst wf_code
      | _ ->
        prerr_endline "too many output file names";
        exit 2
      )
    | Lean ->
      log "Lean Generation...";
      let lean_ast = Backend_lean.Backend.create_script il in
      let lean_str = Backend_lean.Render.render_script_to_string lean_ast in
      (match !odsts with
      | [] ->
        print_endline lean_str
      | [odst] ->
        let oc = Out_channel.open_text odst in
        Fun.protect (fun () -> Out_channel.output_string oc lean_str)
          ~finally:(fun () -> Out_channel.close oc)
      | _ ->
        prerr_endline "too many output file names";
        exit 2
      )
    );
    log "Complete."
  with
  | Util.Error.Error (at, msg) as exn ->
    let msg' =
      if !last_pass <> "" && String.starts_with ~prefix:"validation" msg then
        "(after pass " ^ !last_pass ^ ") " ^ msg
      else
        msg
    in
    Util.Error.print_error at msg';
    Util.Debug_log.log_exn exn;
    exit 1
  | Sys_error msg ->
    flush_all ();
    prerr_endline msg;
    exit 2
  | exn ->
    flush_all ();
    prerr_endline
      (Sys.argv.(0) ^ ": uncaught exception " ^ Printexc.to_string exn);
    prerr_endline "\nBacktrace:";
    Printexc.print_backtrace stderr;
    exit 2