import HigherReconstruction.DiagonalAbsoluteConstructed
import HigherReconstruction.DiagonalStrictLemma23
import HigherReconstruction.DiagonalSignedRecovery
import HigherReconstruction.DiagonalBRTVTwist
import Lean.Util.CollectAxioms

#print axioms HigherReconstruction.DiagonalOrdinary.absoluteKoszulConstructed
#print axioms HigherReconstruction.DiagonalOrdinary.absolute_zero_constructed
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.recover_signed
#print axioms HigherReconstruction.PointRecovery.Morita.OnPerfect.descend
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison.eligible
#print axioms HigherReconstruction.Characteristic.K.Axis.MatrixBar.Concrete.lemma24
#check HigherReconstruction.DiagonalOrdinary.absoluteKoszulConstructed
#check HigherReconstruction.Characteristic.K.HExt.Polar.Split.recover_signed
#check HigherReconstruction.PointRecovery.Morita.Hoch.Standard.uniform

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let q := `HigherReconstruction.Characteristic.K.HExt.Polar.Split.recover_signed
  let (_, st) := ((Lean.CollectAxioms.collect q).run env).run {}
  let yes := #[
    `HigherReconstruction.PointRecovery.Morita.OnPerfect.descend,
    `HigherReconstruction.PointRecovery.Morita.Hoch.Standard.uniform,
    `HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison.restrict,
    `HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison.eligible,
    `HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Koszul]
  let no := #[
    `HigherReconstruction.Periodic.Booth,
    `HigherReconstruction.PeifferBar.NCCR.Restriction,
    `HigherReconstruction.PeifferBar.NCCR.RightMatlisCY]
  for x in yes do
    unless st.visited.contains x do throwError "expected dependency {x}"
  for x in no do
    if st.visited.contains x then throwError "unexpected dependency {x}"
  logInfo m!"{q}: retained {yes.toList}; absent {no.toList}"

