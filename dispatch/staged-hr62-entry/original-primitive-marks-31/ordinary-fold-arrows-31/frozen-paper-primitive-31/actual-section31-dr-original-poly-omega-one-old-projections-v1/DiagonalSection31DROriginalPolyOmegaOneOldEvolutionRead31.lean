import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneOldEvolutionRow31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneSlopeResidualCut31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneZeroHorizontalCompare31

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
theorem nativePolyOmegaOne_toOld_slope31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ)
    (hc : ((polyOps k o W).curv ((polyOps k o W).omegaWireCoords31 z) 1).val m = 0) :
    nativePolyOmegaOne_oldEvolutionRow31 o W z m := by
  let A := polyOps k o W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Weight.Trunc k I W 1 m
  let U := Weight.Trunc k I W 0 m
  let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  have hB := nativePolyOmegaOne_mixedCutFixed31 o W z m
  have h := Line.evolution_fromZeroHorizontalReads31 R L (nativePolyOmegaOne_shiftedSwap31 o W m)
    (z.1.val m) (z.2.val m) y₁ ((A.vertical X 1).val m)
    ((A.term X 1 0).val m) ((A.term X 1 1).val m) ((A.curv X 1).val m)
    (nativePolyOmegaOne_slopeResidualCut31 o W z m)
    (nativePolyOmegaOne_verticalAt31 (o:=o) z m) hB.1 hB.2 ((A.D 0).omegaSignedOddAt_eq_neg31 z.2 m)
  let D : Weight.Trunc k I W 0 m →ₗ[k] Weight.Trunc k I W 1 m := 0
  have hzero : D.rTensor (Polynomial k) (z.2.val m) = 0 := by
    rw [show D = 0 from rfl, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have he : (A.curv X 1).val m = 0 := hc
  have old := h.mp he
  change Polynomial.derivative.lTensor V (z.1.val m) =
    D.rTensor (Polynomial k) (z.2.val m) +
      HigherReconstruction.OddRoof.CompletedInterval.bracket R (z.1.val m) (z.2.val m)
  rw [hzero, zero_add]
  exact old

#print axioms nativePolyOmegaOne_toOld_slope31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
