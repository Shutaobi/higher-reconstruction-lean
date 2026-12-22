import HigherReconstruction.GZEndMarkedOrbit
import Lean.Util.CollectAxioms
/-! # Kernel transition ledger for the §7.3 orbit endpoint
Do not infer that explicit hypotheses have been constructed merely because
the theorem has no custom axioms. This command inspects the proof AND type. -/
open Lean Elab Command
run_cmd do
  let nm := `HigherReconstruction.PeifferBar.Adjoined.homogeneous_marked_original_orbit
  let env ← getEnv
  unless (env.find? nm).isSome do throwError "missing audited endpoint {nm}"
  let (_, s) := ((Lean.CollectAxioms.collect nm).run env).run {}
  for used in #[
      `HigherReconstruction.FiniteQuotient.Recognition.HasMarkedModel,
      `HigherReconstruction.PCDual.GZ.Literal.OriginalArrow,
      `HigherReconstruction.PCDual.Joint.Canonical.start,
      `HigherReconstruction.FiniteQuotient.Recognition.model_from_min,
      `HigherReconstruction.PCDual.GZ.Jacobi.KY.kellerYang,
      `HigherReconstruction.PCDual.GZ.Jacobi.Extension.model_of_local,
      `HigherReconstruction.PCDual.GZ.Jacobi.h0,
      `HigherReconstruction.Moser.AffineZariski.ChevalleyOpen,
      `HigherReconstruction.Moser.InverseLimit.AffineNullstellensatz] do
    unless (env.find? used).isSome do throwError "unknown expected name {used}"
    unless s.visited.contains used do throwError "expected dependency missing: {used}"
    logInfo m!"retained: {used}"
  for unused in #[
      `HigherReconstruction.HHPrimitive.COS.HasEnvelope,
      `HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.COS41,
      `HigherReconstruction.PeifferBar.NCCR.RightMatlisCY,
      `HigherReconstruction.PCDual.GZ.Literal.h0Jacobi] do
    if s.visited.contains unused then throwError "unexpected dependency: {unused}"
    logInfo m!"not invoked: {unused}"

