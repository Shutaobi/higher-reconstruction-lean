import HigherReconstruction.PeifferKnorrerSupport
import HigherReconstruction.PeifferContactNCCR
import HigherReconstruction.HHCOSFollow
import Lean.Util.CollectAxioms

/-! # The common stabilized presentation is not a prescribed quotient mark -/
open Lean Elab Command

#print axioms HigherReconstruction.PeifferBar.Adjoined.fullOver
#print axioms HigherReconstruction.PeifferBar.Adjoined.Enhanced.full_path
#print axioms HigherReconstruction.PeifferBar.Adjoined.read_fixed
#print axioms HigherReconstruction.HHPrimitive.COS.follows_first

run_cmd do
  let env ← getEnv
  let common := `HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic.Common
  let fullOver := `HigherReconstruction.PeifferBar.Adjoined.fullOver
  let stable := `HigherReconstruction.ResidueDual.Node.Chart.Equation.original_stable
  let entries : Array (Name × Array Name × Array Name) := #[
    (`HigherReconstruction.ResidueDual.Node.Chart.Equation.supported_of_profile,
      #[stable, common, `HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic.support],
      #[fullOver, `HigherReconstruction.PeifferBar.Adjoined.fixed_phi]),
    (`HigherReconstruction.PeifferBar.Adjoined.read_fixed,
      #[fullOver, `HigherReconstruction.PeifferBar.Adjoined.fixed_phi,
        `HigherReconstruction.PeifferBar.Adjoined.Enhanced.full_path,
        `HigherReconstruction.ResidueDual.Node.Chart.Equation.read_full],
      #[common, stable, `HigherReconstruction.ResidueDual.Node.Chart.Equation.full_of_profile])]
  for (n, required, excluded) in entries do
    let (_, st) := ((Lean.CollectAxioms.collect n).run env).run {}
    for a in required do
      unless st.visited.contains a do throwError "{n}: expected {a}"
    for a in excluded do
      if st.visited.contains a then throwError "{n}: unexpected {a}"
    logInfo m!"{n}: retained {required.toList}; absent {excluded.toList}"

