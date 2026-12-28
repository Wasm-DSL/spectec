(*

A pass that:
- Removes all definitions marked hint(ignore "<backend name 1>" "<backend name 2>" ...)
- If any remaining code references the removed definitions, throw an error. In
  this way, the user is responsible for making sure that the definitions marked
  hint(ignore "<backend name 1>" "<backend name 2>" ...) can all be removed cleanly.

*)
type backend = Lean | Rocq | Isabelle

val transform : Il.Ast.script -> b:backend option -> Il.Ast.script
