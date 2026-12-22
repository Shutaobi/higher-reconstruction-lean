import HigherReconstruction.DiagonalPaintAtlas
import HigherReconstruction.DiagonalGraphRecognition

/-! Apply the frozen two-color cancellation to the chosen chart
route, rather than selecting a different route after finding W. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem chosenUniformAxisTwist21 (C : Chart T b) (C' : Chart U b')
    (P : Hoch.Uniform.{u,u} k) (G : Route C.geometry C'.geometry) :
    ∃ W : Potential k T, ∀ i : J,
      (G.center (C'.acting (P₀:=C'.thick) i)).val
        (⟨C.twist W,C.contains C.supported W⟩ : C.geometry.Obj) = 0 := by
  let A := (C.rawOf P).keller
  let B := (C'.rawOf P).keller
  have e := C.onGenerators_natural C' A.point B.point (P.panels.large.trace G)
  exact C.chosen_simultaneous C' e A.natural B.natural

#print axioms chosenUniformAxisTwist21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
