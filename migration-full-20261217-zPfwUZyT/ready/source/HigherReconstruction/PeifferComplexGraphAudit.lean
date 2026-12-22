import HigherReconstruction.PeifferComplexGraphTransport
import Lean.Util.CollectAxioms
/-! Verify the actual kernel dependency walk (types and proof terms),
not just the displayed binder list. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let banned : Array Name := #[
    `HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Palette.Classification,
    `HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Spec.Classify,
    `HigherReconstruction.ResidueDual.Node.Chart.Equation.AnalyticRealization,
    `HigherReconstruction.ContactDescent.Small.Bridge.Presents]
  for n in #[
      `HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family.selected_route,
      `HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family.selected_keller,
      `HigherReconstruction.ResidueDual.Node.Chart.Equation.graph_residual,
      `HigherReconstruction.ResidueDual.Node.Chart.Equation.graph_finish] do
    unless (env.find? n).isSome do throwError "missing audited theorem {n}"
    let (_, s) := ((Lean.CollectAxioms.collect n).run env).run {}
    for b in banned do
      if s.visited.contains b then throwError "{n} uses the forbidden comparison {b}"
    logInfo m!"{n}: no Classify, Classification, AnalyticRealization or Presents in kernel dependencies"

