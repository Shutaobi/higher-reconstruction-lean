import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneEvolutionReads31

/-! The source degree-one Ω₁ curvature is the original polynomial
evolution equation, by its independently proved finite reads. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_slopeResidualCut31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X := A.omegaWireCoords31 z
    (A.curv X 1).val m =
      (A.vertical X 1).val m + (2:k)⁻¹ • ((A.term X 1 0).val m + (A.term X 1 1).val m) := by
  intro A X
  rw [A.omegaOne_curvCut_read31 X m, nativePolyOmegaOne_horizontalZeroAt31 o W z m, zero_add]

#print axioms nativePolyOmegaOne_slopeResidualCut31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
