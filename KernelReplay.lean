import Lean
import Lean.Replay

/- A second pass over one trusted, non-module-system .olean built locally.
   Only its imports are loaded. The project is submitted to the same Lean
   kernel again, without rerunning its tactics. Never load an untrusted
   binary file. The pinned Lean release and its libraries remain trusted. -/
open Lean

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected one local .olean path"
  initSearchPath (← findSysroot)
  let (m, _) ← readModuleData file
  if m.isModule then throw <| IO.userError "expected a single-file legacy module"
  if m.constants.isEmpty then throw <| IO.userError "empty module"
  let base ← importModules m.imports {} 0
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut proofs := 0
  for c in m.constants do
    if entries.contains c.name || base.contains c.name then
      throw <| IO.userError s!"duplicate declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"unexpected new axiom {c.name}"
    if c.isUnsafe || c.isPartial then
      skipped := skipped + 1
    else
      if c.type.hasSorry || (c.value? (allowOpaque := true)).any Expr.hasSorry then
        throw <| IO.userError s!"unexpected sorry in {c.name}"
    if let .thmInfo _ := c then proofs := proofs + 1
    entries := entries.insert c.name c
  let checked ← Environment.replay entries base
  for c in m.constants do
    unless c.isUnsafe || c.isPartial do
      let some d := checked.find? c.name
        | throw <| IO.userError s!"missing replayed declaration {c.name}"
      unless d.type == c.type do
        throw <| IO.userError s!"type mismatch {c.name}"
  for n in [`WH10.lines_iff, `WH10.cyclic_boundedness,
            `WH10.geometric_boundedness, `Review10.boundedness] do
    let some (.thmInfo _) := checked.find? n
      | throw <| IO.userError s!"missing target theorem {n}"
    unless entries.contains n do throw <| IO.userError s!"not local {n}"
    IO.println s!"Checked {n}"
  IO.println s!"PASS  Lean.Environment.replay checked {entries.size - skipped} of {entries.size} entries, {proofs} theorem entries, {skipped} unsafe or partial entries skipped."
