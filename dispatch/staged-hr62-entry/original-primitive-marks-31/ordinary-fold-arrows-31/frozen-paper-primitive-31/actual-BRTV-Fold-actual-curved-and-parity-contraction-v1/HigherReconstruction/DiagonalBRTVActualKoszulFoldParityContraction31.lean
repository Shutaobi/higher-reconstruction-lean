import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteMF31

/-! Project the actual total curvature contraction onto the original
opposite parity. This proves both parity contractions by *one* direct
calculation with the genuine old Fold projectors. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)

def foldParityProjectedHomotopy31 (G : Module.End (P k I) (foldTotalCarrier31 A)) (p q : ℤ) :
    foldParityRange31 A p →ₗ[P k I] foldParityRange31 A q :=
  ((foldParityRangeProject31 A q).comp G).domRestrict _

theorem foldParityProjectedContraction31 (G : Module.End (P k I) (foldTotalCarrier31 A))
    (hG : foldTotalCurved31 A * G + G * foldTotalCurved31 A = 1)
    (p q : ℤ) (e : p%2=(q+1)%2) (e' : q%2=(p+1)%2) :
    (foldParityRangeD31 A q p e).comp (foldParityProjectedHomotopy31 A G p q) +
      (foldParityProjectedHomotopy31 A G q p).comp (foldParityRangeD31 A p q e') = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change foldTotalCurved31 A (foldParityProject31 A q (G x.val)) +
    foldParityProject31 A p (G (foldTotalCurved31 A x.val)) = x.val
  have hc := LinearMap.congr_fun (foldParityProject_curved31 A q p e) (G x.val)
  change foldParityProject31 A p (foldTotalCurved31 A (G x.val)) =
    foldTotalCurved31 A (foldParityProject31 A q (G x.val)) at hc
  rw [← hc, ← map_add]
  have hx := LinearMap.congr_fun hG x.val
  change foldTotalCurved31 A (G x.val) + G (foldTotalCurved31 A x.val) = x.val at hx
  rw [hx]
  exact congrArg Subtype.val (LinearMap.congr_fun (foldParityRange_retract31 A p) x)

#print axioms foldParityProjectedHomotopy31
#print axioms foldParityProjectedContraction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
