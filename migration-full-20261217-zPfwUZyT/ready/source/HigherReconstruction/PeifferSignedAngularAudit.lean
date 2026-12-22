import HigherReconstruction.PeifferSignedAngular
import HigherReconstruction.PeifferKnorrerRebase
import Lean.Util.CollectAxioms

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let p := `HigherReconstruction.ResidueDual.Node.Chart.Equation.residual_signed_of_read
  let (_, st) := ((Lean.CollectAxioms.collect p).run env).run {}
  let retained := #[
    `HigherReconstruction.Characteristic.K.HExt.Polar.Split.recover_signed,
    `HigherReconstruction.ResidueDual.Node.Chart.Equation.chart,
    `HigherReconstruction.ResidueDual.Node.Chart.Equation.reduce_residual,
    `HigherReconstruction.ResidueDual.Node.Chart.Equation.graph_residual_of_read,
    `HigherReconstruction.ResidueDual.Node.Chart.Equation.EndpointReads,
    `HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Family.selected_route]
  let absent := #[
    `HigherReconstruction.ResidueDual.Node.Chart.Equation.AnalyticRealization,
    `HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular.Spec.Classify,
    `HigherReconstruction.PeifferBar.NCCR.RightMatlisCY,
    `HigherReconstruction.Periodic.Booth]
  for n in retained do
    unless st.visited.contains n do throwError "expected actual dependency {n}"
  for n in absent do
    if st.visited.contains n then throwError "unexpected dependency {n}"
  logInfo m!"{p}: retained {retained.toList}; absent {absent.toList}"

