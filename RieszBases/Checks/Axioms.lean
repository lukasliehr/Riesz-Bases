module

public import Solution
public import RieszBases
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
meta import Lean.Util.FoldConsts

/-!
# Axiom audit

Run `lake env lean RieszBases/Checks/Axioms.lean` after `lake build`.
The audit checks the transitive dependencies of the public proof and
its main ingredients. An unexpected axiom gives a dependency path.
-/

open Lean

meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Trace just those dependencies that have an extra axiom. Traverse both
the type and proof. This also reports any unexpected axiom by name. -/
meta partial def checkDeps (path : List Name) (decl : Name) : CoreM Unit := do
  if path.contains decl then return
  let bad := (← collectAxioms decl).filter fun n =>
    !(allowed.contains n)
  if bad.isEmpty then return
  let ci ← getConstInfo decl
  let path' := decl :: path
  if ci.isAxiom then
    logInfo m!"{String.intercalate " → " (path'.reverse.map toString)}"
    return
  for dep in ci.type.getUsedConstants do checkDeps path' dep
  if let some v := ci.value? (allowOpaque := true) then
    for dep in v.getUsedConstants do checkDeps path' dep

run_cmd Lean.Elab.Command.liftCoreM do
  let results := [
    ``RieszBases.closure_shape_of_admits,
    ``RieszBases.mainResult_le_two,
    ``RieszBases.IsParallelotope.admits,
    ``RieszBases.Nazarov.exists_unbalanced_cap,
    ``RieszBases.Evaluation.exists_samples,
    ``RieszBases.Multiscale.Triangular.eventually_bijective,
    ``RieszBases.Multiscale.Expansion.admits,
    ``RieszBases.Multiscale.FirstOrder.expansion,
    ``RieszBases.Multiscale.FoldedSystem.admits,
    ``RieszBases.Folding.lattice_basis,
    ``RieszBases.Relations.NewtonPair.division,
    ``RieszBases.Relations.Parameters.jet_kernel,
    ``RieszBases.Construction.Guards.patch,
    ``RieszBases.Kato.lift_gap,
    ``RieszBases.CircleCut.Pairing.circle_bound,
    ``RieszBases.HullTwist.ridge_fiber,
    ``RieszBases.Cancellation.defect_balance,
    ``RieszBases.Cancellation.Corner.balance,
    ``RieszBases.facets_of_ridge_data,
    ``RieszBases.Criterion.Stage.admits,
    ``RieszBases.Construction.sufficiency_of_programs,
    ``RieszBases.Construction.Normal.families,
    ``RieszBases.Cuts.realization,
    ``RieszBases.Construction.Subdivision.graph_split,
    ``RieszBases.Construction.Subdivision.exists_decomposition,
    ``RieszBases.Construction.Subdivision.Decomposition.qRun,
    ``RieszBases.Construction.GraphRun.all,
    ``RieszBases.Construction.plans_of_decompositions,
    ``RieszBases.plans_of_normal,
    ``RieszBases.programs_of_normal,
    ``RieszBases.Ridge.exists_ridge_data,
    ``RieszBases.statementB,
    ``RieszBases.necessity,
    ``RieszBases.statementA,
    ``RieszBases.prop_facets,
    ``RieszBases.mainResult,
    ``MainResult
  ]
  for decl in results do
    let used ← collectAxioms decl
    let extra := used.filter fun ax => !(allowed.contains ax)
    unless extra.isEmpty do
      checkDeps [] decl
      throwError "{decl} has additional axioms {extra}"
    if decl == ``MainResult then
      for ax in allowed do
        unless used.contains ax do
          throwError "MainResult is missing expected axiom {ax}"
  logInfo m!"Checked {results.length} declarations."

#print axioms MainResult
