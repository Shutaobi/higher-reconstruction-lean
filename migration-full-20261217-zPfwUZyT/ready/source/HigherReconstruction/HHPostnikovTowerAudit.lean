import HigherReconstruction.HHCOSTaggedLifting
import HigherReconstruction.HHRebaseIntrinsic
import HigherReconstruction.HHPrimitiveAdic
import Lean.Util.CollectAxioms
/-! # Trace the actual lift, including its original q-augmentation and tower -/
open Lean Elab Command

#print axioms HigherReconstruction.HHPrimitive.Rebase.postnikov
#print axioms HigherReconstruction.HHPrimitive.Cut.determination
#print axioms HigherReconstruction.HHPrimitive.Tape.full
#print axioms HigherReconstruction.HHPrimitive.Tape.compose
#print axioms HigherReconstruction.HHPrimitive.COS.follows_iff
#print axioms HigherReconstruction.HHPrimitive.Differential.adic_primitive

run_cmd do
  let env ← getEnv
  let entries : Array (Name × Array Name × Array Name) := #[
    (`HigherReconstruction.HHPrimitive.Rebase.postnikov,
      #[`HigherReconstruction.HHPrimitive.Rebase.stagePhi,
        `HigherReconstruction.HHPrimitive.Cut.determination,
        `HigherReconstruction.HHPrimitive.StageData.correct_from_Q,
        `HigherReconstruction.HHPrimitive.Differential.adic_primitive,
        `HigherReconstruction.HHPrimitive.Tape.full,
        `HigherReconstruction.HHPrimitive.Tape.compose],
      #[`HigherReconstruction.HHPrimitive.COS.HasEnvelope]),
    (`HigherReconstruction.HHPrimitive.COS.Tagged.lift_cut,
      #[`HigherReconstruction.HHPrimitive.COS.Tagged.toCutAt_maps,
        `HigherReconstruction.HHPrimitive.COS.Tagged.toCutAt_reads,
        `HigherReconstruction.HHPrimitive.COS.projectTrunc_cut,
        `HigherReconstruction.HHPrimitive.COS.follows_iff,
        `HigherReconstruction.HHPrimitive.COS.HasEnvelope,
        `HigherReconstruction.HHPrimitive.Rebase.postnikov],
      #[`HigherReconstruction.Periodic.Booth,
        `HigherReconstruction.PeifferBar.NCCR.Restriction,
        `HigherReconstruction.PeifferBar.NCCR.RightMatlisCY])]
  for (n, required, excluded) in entries do
    let (_, st) := ((Lean.CollectAxioms.collect n).run env).run {}
    for a in required do
      unless st.visited.contains a do throwError "{n}: expected {a}"
    for a in excluded do
      if st.visited.contains a then throwError "{n}: unexpected {a}"
    logInfo m!"{n}: retained {required.toList}; absent {excluded.toList}"

