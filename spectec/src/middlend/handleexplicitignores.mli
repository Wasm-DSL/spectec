(*

A pass that:
- Removes all definitions marked hint(nobackendrender)
- If any remaining code references the removed definitions, throw an error. In
  this way, the user is responsible for making sure that the definitions marked
  hint(nobackendrender) can all be removed cleanly.

*)
val transform : Il.Ast.script -> Il.Ast.script
