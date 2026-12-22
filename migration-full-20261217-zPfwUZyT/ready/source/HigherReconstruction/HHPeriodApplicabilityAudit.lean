import HigherReconstruction.HHPeriodLiteralSquare
import HigherReconstruction.HHPeriodDetermination
import HigherReconstruction.GZLiteralOriginalTheorem
import Lean.Util.CollectAxioms
/-! # Dependency checks distinguishing periodic support and completed deletion -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let entries : Array (Name × Array Name × Array Name) := #[
    (`HigherReconstruction.Periodic.Cat.DG.Presentation.of_strict_square,
      #[`HigherReconstruction.Periodic.Booth,
        `HigherReconstruction.Periodic.Cat.DG.Strict.endMap,
        `HigherReconstruction.Periodic.Cat.DG.Presentation.same_arrow],
      #[`HigherReconstruction.PeifferBar.NCCR.Restriction,
        `HigherReconstruction.PeifferBar.NCCR.RightMatlisCY]),
    (`HigherReconstruction.Periodic.Cat.DG.Model.supported,
      #[`HigherReconstruction.Periodic.Cat.DG.Presentation.comparison,
        `HigherReconstruction.Periodic.Cat.DG.Model.Target,
        `HigherReconstruction.Periodic.Cat.Rep.Geometry.nested,
        `HigherReconstruction.Periodic.Cat.Rep.Takahashi,
        `HigherReconstruction.Periodic.Cat.Path.finite],
      #[`HigherReconstruction.PeifferBar.NCCR.Restriction,
        `HigherReconstruction.PeifferBar.NCCR.RightMatlisCY,
        `HigherReconstruction.Periodic.Cat.DG.SectionTwo]),
    (`HigherReconstruction.PCDual.GZ.Literal.ordinary_ginzburg_original,
      #[`HigherReconstruction.PCDual.GZ.Literal.OriginalArrow,
        `HigherReconstruction.PCDual.Joint.Canonical.start,
        `HigherReconstruction.PCDual.Unbounded.Raw.Zigzag.deleted],
      #[`HigherReconstruction.Periodic.Booth,
        `HigherReconstruction.PeifferBar.NCCR.Restriction,
        `HigherReconstruction.Periodic.Cat.Rep.Takahashi])]
  for (n, yes, no) in entries do
    unless (env.find? n).isSome do throwError "missing {n}"
    let (_, s) := ((Lean.CollectAxioms.collect n).run env).run {}
    for k in yes do
      unless s.visited.contains k do throwError "{n} is expected to use {k}"
    for k in no do
      if s.visited.contains k then throwError "{n} unexpectedly uses {k}"
    logInfo m!"{n}: retained {yes.toList}; absent {no.toList}"

