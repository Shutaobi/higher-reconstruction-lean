import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenReads31
import HigherReconstruction.HRFormsSourceApply

/-! Same source and same original Schouten half-bracket, at exterior
degree zero of the installed one-simplex. The finite cut does not
restrict the degree of its interval polynomial. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]


theorem nativePolyOmegaOne_evenResidualCut31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X := A.omegaWireCoords31 z
    (A.curv X 0).val m = (2:k)⁻¹ • (A.term X 0 0).val m := by
  intro A X
  have hH := (A.horizontalCut_at X m 0).symm.trans (Seed.horizontal_zero o (A.slice X m) 0)
  rw [A.omegaOne_curvEvenCut_read31 X m, hH, zero_add]

#print axioms nativePolyOmegaOne_evenResidualCut31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
