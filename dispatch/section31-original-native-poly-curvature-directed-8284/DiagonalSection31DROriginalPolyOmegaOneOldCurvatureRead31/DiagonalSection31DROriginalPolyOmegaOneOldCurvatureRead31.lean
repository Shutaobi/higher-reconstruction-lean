import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneOldCurvatureRow31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneEvenBinaryAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneZeroHorizontalCompare31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneEvenResidualCut31

/-! Read an individual native Ω₁ curvature row in the old finite
CompletedInterval.Equations, and reinsert the same row in the other
 direction. No simultaneous native curvature iff is elaborated. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (Equations)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_toOld_even31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ)
    (hc : ((polyOps k o W).curv ((polyOps k o W).omegaWireCoords31 z) 0).val m = 0) :
    nativePolyOmegaOne_oldCurvatureRow31 o W z m := by
  let A := polyOps k o W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Weight.Trunc k I W 1 m
  let E := Weight.Trunc k I W 2 m
  let R : V →ₗ[k] V →ₗ[k] E := DR.Vectors.op o k W 1 1 m
  have h := Line.even_fromZeroHorizontalReads31 R (z.1.val m) ((A.term X 0 0).val m)
    ((A.curv X 0).val m) (nativePolyOmegaOne_evenResidualCut31 o W z m)
    (nativePolyOmegaOne_evenBinaryAt31 o W z m)
  let D : Weight.Trunc k I W 1 m →ₗ[k] Weight.Trunc k I W 2 m := 0
  have hzero : D.rTensor (Polynomial k) (z.1.val m) = 0 := by
    rw [show D = 0 from rfl, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have he : (A.curv X 0).val m = 0 := hc
  have old := h.mp he
  change D.rTensor (Polynomial k) (z.1.val m) +
    (2:k)⁻¹ • HigherReconstruction.OddRoof.CompletedInterval.bracket R (z.1.val m) (z.1.val m) = 0
  rw [hzero, zero_add]
  exact old

#print axioms nativePolyOmegaOne_toOld_even31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
