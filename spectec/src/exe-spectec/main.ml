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

(* This list declares the intended order of passes.

Because passes have dependencies, and because some flags enable multiple
passers (--all-passes, some targets), we do _not_ want to use the order of
flags on the command line.
*)
let _skip_passes = [ Unthe ]  (* Not clear how to extend them to indexed types *)
let all_passes = [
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
  DatatypeDiet;
  SinglePatternMatch
]

type file_kind =
  | Spec
  | Patch
  | Output

let target = ref Check
let lean_il_json = ref false  (* with target Lean: write the IL as JSON instead of the Lean file *)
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

module PS = Set.Make(struct type t = pass let compare = compare; end)
let selected_passes = ref (PS.empty)
let enable_pass pass = selected_passes := PS.add pass !selected_passes

let sideconditions_on_defs = ref true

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
  | HandleExplicitIgnores -> "Strip defs tagged hint(nobackendrender), and everything derived from them, before any other pass runs"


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
  | HandleExplicitIgnores -> Middlend.Handleexplicitignores.transform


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

let pass_argspec pass : Arg.key * Arg.spec * Arg.doc =
  "--" ^ pass_flag pass, Arg.Unit (fun () -> enable_pass pass), " " ^ pass_desc pass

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
  "--lean", Arg.Unit (fun () -> target := Lean),
    " Generate Lean definitions (-o out.lean, default stdout) with spectec-lean, the Lean backend in src/backend-lean (built there with `lake build`): $SPECTEC_LEAN, else src/backend-lean/.lake/build/bin/spectec-lean of the source tree this executable is in (which must be built), else (outside a source tree) spectec-lean on PATH";
  "--lean-il-json", Arg.Unit (fun () -> target := Lean; lean_il_json := true),
    " Write the IL that --lean translates (after the same passes) as JSON instead, the input of spectec-lean (-o out.json, default stdout)";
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
] @ List.map pass_argspec all_passes @ [
  "--all-passes", Arg.Unit (fun () -> List.iter enable_pass all_passes)," Run all passes";

  "--test-version", Arg.Int (fun i -> Backend_interpreter.Construct.version := i; Il2al.Translate.version := i), " Wasm version to assume for tests (default: 3)";
  "--wf-state", Arg.String set_wf_state, " Denotes the placement of wfness relations for the remove-indexed-types pass 
    (default: minimal):
    minimal: Places wfness premises for terms that do not appear in the conclusion
    all: Places wfness premises whenever it encounters a term that needs it
    none: Does not place any wfness premises";
  "-help", Arg.Unit ignore, "";
  "--help", Arg.Unit ignore, "";
] )


(* Main *)

let log s = if !logging then Printf.printf "== %s\n%!" s


(* Lean backend: --lean runs the executable spectec-lean, built from the Lake project in src/backend-lean, on the IL
   as JSON (Backend_lean.Il_json, the output of --lean-il-json). *)

let spectec_lean = "spectec-lean"

(* The spectec-lean to run (an absolute path):
   1. $SPECTEC_LEAN, if set and not empty (if it is not a file: error, exit 2);
   2. else, if the directory of this executable is inside a spectec source tree, the in-tree build
      A/src/backend-lean/.lake/build/bin/spectec-lean, where A is the nearest ancestor that has
      src/backend-lean/lakefile.toml (spectec/ for both spectec/spectec of `make exe` and
      _build/default/src/exe-spectec/main.exe); if that is not built: error, exit 2 (no fallback to PATH, so that a
      spectec-lean of another tree or version is not picked up silently);
   3. else (an installed spectec) spectec-lean in a directory of $PATH; none: error, exit 2. *)
let find_spectec_lean () : string =
  let absolute p = if Filename.is_relative p then Filename.concat (Sys.getcwd ()) p else p in
  let is_file p = Sys.file_exists p && not (Sys.is_directory p) in
  let under dir path = List.fold_left Filename.concat dir path in
  match Sys.getenv_opt "SPECTEC_LEAN" with
  | Some p when p <> "" ->
    if is_file p then absolute p else
    cmd_error ("SPECTEC_LEAN is " ^ p ^ ", which is not a file")
  | _ ->
    let rec source_root dir =
      if is_file (under dir ["src"; "backend-lean"; "lakefile.toml"]) then Some dir else
      let parent = Filename.dirname dir in
      if parent = dir then None else source_root parent
    in
    match source_root (Filename.dirname (absolute Sys.executable_name)) with
    | Some root ->
      let p = under root ["src"; "backend-lean"; ".lake"; "build"; "bin"; spectec_lean] in
      if is_file p then p else
      cmd_error ("--lean needs the Lean backend executable " ^ spectec_lean ^ ", which is not built in " ^
        under root ["src"; "backend-lean"] ^ "; build it with `lake build` there, or set SPECTEC_LEAN to its path")
    | None ->
      let on_path =
        String.split_on_char ':' (Option.value (Sys.getenv_opt "PATH") ~default:"")
        |> List.find_map (fun dir ->
          let p = Filename.concat (if dir = "" then Filename.current_dir_name else dir) spectec_lean in
          if is_file p then Some (absolute p) else None)
      in
      match on_path with
      | Some p -> p
      | None ->
        cmd_error ("--lean needs the Lean backend executable " ^ spectec_lean ^ ", which was not found on PATH; " ^
          "set SPECTEC_LEAN to its path")

(* Translates il with spectec-lean: writes the IL JSON to a temporary file in $TMPDIR (default /tmp; it must be
   writable), runs `spectec-lean TMP.json [-o odst]` (without odst it prints the Lean file to stdout) with
   $SPECTEC_ARGV0 = our argv.(0) (the program name it prints in "uncaught exception" lines, as this driver does), and
   removes the file afterwards: also on an exception, and on SIGTERM or SIGHUP (the handler removes it and exits
   with 2; OCaml runs it only once Sys.command has returned, i.e. after spectec-lean has ended). On SIGKILL the file
   stays. Returns spectec's exit code: spectec-lean's 0 (ok), 1 (translation error) or 2 (uncaught exception, usage
   or I/O error), else 2 after a message: "was killed by signal N" for a shell status 128 + N (N <= 64; a
   heuristic, spectec-lean itself exits only with 0, 1 or 2), else "failed with exit status N". *)
let run_spectec_lean (il : Il.Ast.script) (odst : string option) : int =
  let exe = find_spectec_lean () in
  let json = Backend_lean.Il_json.string_of_script il in
  let tmp = Filename.temp_file "spectec-il-" ".json" in
  let remove_tmp () = try Sys.remove tmp with Sys_error _ -> () in
  let status =
    Fun.protect ~finally:remove_tmp (fun () ->
      Out_channel.with_open_bin tmp (fun oc -> Out_channel.output_string oc json);
      let args = tmp :: (match odst with None -> [] | Some odst -> ["-o"; odst]) in
      (* the shell's `NAME=value command` rather than env(1): env would take an executable path that contains '='
         for another assignment *)
      let cmd = "SPECTEC_ARGV0=" ^ Filename.quote Sys.argv.(0) ^ " " ^ Filename.quote_command exe args in
      log ("Running " ^ cmd ^ "...");
      flush_all ();  (* what we printed so far (e.g. front-end warnings) comes before the output of spectec-lean *)
      let on_signal = Sys.Signal_handle (fun _ -> remove_tmp (); exit 2) in
      let set sg h = try Some (sg, Sys.signal sg h) with Invalid_argument _ | Sys_error _ -> None in
      let old = List.filter_map (fun sg -> set sg on_signal) [Sys.sigterm; Sys.sighup] in
      Fun.protect ~finally:(fun () -> List.iter (fun (sg, h) -> Sys.set_signal sg h) old)
        (fun () -> Sys.command cmd)
    )
  in
  match status with
  | 0 | 1 | 2 -> status
  | _ ->
    flush_all ();
    let what =
      if status > 128 && status <= 128 + 64 then "was killed by signal " ^ string_of_int (status - 128)
      else "failed with exit status " ^ string_of_int status
    in
    prerr_endline (Sys.argv.(0) ^ ": " ^ exe ^ " " ^ what);
    2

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

    (match !target with
    | Prose _ | Splice _ | Interpreter _ ->
      enable_pass Sideconditions;
    | Rocq | Lean ->
      enable_pass HandleExplicitIgnores;
      enable_pass Sideconditions;
      enable_pass Totalize;
      enable_pass Else;
      enable_pass TypeFamilyRemoval;
      enable_pass Undep;
      enable_pass Uncaseremoval;
      enable_pass Sub;
      enable_pass SubExpansion;
      enable_pass ImproveIds;
      enable_pass AliasDemut;
      enable_pass DefToRel;
      enable_pass Ite;
      enable_pass ElseSimp;
      enable_pass PatSimp;
      enable_pass LetIntroMech;
      sideconditions_on_defs := true;
    | _ when !print_al || !print_al_o <> "" ->
      enable_pass Sideconditions;
    | _ -> ()
    );

    let il =
      List.fold_left (fun il pass ->
        if not (PS.mem pass !selected_passes) then il else
        (
          last_pass := pass_flag pass;
          pass_count := !pass_count + 1;
          log ("Running pass " ^ pass_flag pass ^ "...");
          let il = run_pass pass il in
          if !print_all_il then print_il il;
          print_il_to !last_pass !pass_count il;
          log ("IL Validation after pass " ^ pass_flag pass ^ "...");
          Il.Valid.valid il;
          il
        )
      ) il all_passes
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
    | Lean when !lean_il_json ->
      log "Lean IL JSON Generation...";
      let json = Backend_lean.Il_json.string_of_script il in
      (match !odsts with
      | [] ->
        print_string json
      | [odst] ->
        let oc = Out_channel.open_text odst in
        Fun.protect (fun () -> Out_channel.output_string oc json)
          ~finally:(fun () -> Out_channel.close oc)
      | _ ->
        prerr_endline "too many output file names";
        exit 2
      )
    | Lean ->
      log "Lean Generation...";
      let odst =
        match !odsts with
        | [] -> None
        | [odst] -> Some odst
        | _ ->
          prerr_endline "too many output file names";
          exit 2
      in
      let rc = run_spectec_lean il odst in
      if rc <> 0 then exit rc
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
