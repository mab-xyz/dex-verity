import Dex

/-! `lake env lean scripts/CheckAxioms.lean`: every theorem declared in a `Dex.*` module depends
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Silent when they
do; an error listing the offenders otherwise. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`Dex).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    checked := checked + 1
    let axs ← liftCoreM (Lean.collectAxioms n)
    let extra := axs.filter (fun a => !std.contains a)
    unless extra.isEmpty do bad := bad.push (n, extra)
  if checked == 0 then throwError "no Dex theorem found"
  unless bad.isEmpty do
    throwError m!"{bad.size} theorem(s) use non-standard axioms: {bad.toList}"
