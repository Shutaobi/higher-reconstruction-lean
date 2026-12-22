import HigherReconstruction.DiagonalBRTVActualKoszulKFreeFoldCross31

/-! Exact absolute K-free generator contraction on the same Fold total
carrier. No acyclicity, regularity hypothesis or abstract generator
equivalence is used to annihilate the actual K-free object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh
universe u
variable {k I : Type u} [Field k] (F : P k I) (C : BoundedCoh (P k I))
set_option maxRecDepth 4300

local notation "W" => literalKFreeCone31 F C

theorem literalKFreeFoldCross_contract31 :
    foldTotalCurved31 (W) * literalKFreeFoldCross31 F C +
      literalKFreeFoldCross31 F C * foldTotalCurved31 (W) = 1 := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change ((foldTotalD31 (W) + foldTotalH31 (W))
      (literalKFreeFoldCross31 F C (foldTotalIn31 (W) i x))) +
    literalKFreeFoldCross31 F C ((foldTotalD31 (W) + foldTotalH31 (W)) (foldTotalIn31 (W) i x)) =
      foldTotalIn31 (W) i x
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add,
    literalKFreeFold_dCross_on31, literalKFreeFold_hCross_on31,
    literalKFreeFold_crossD_on31, literalKFreeFold_crossH_on31]
  let U := foldTotalIn31 (W) ((i+1)+1)
  let V := foldTotalIn31 (W) i
  have h₀ : U (C.cochain.d (i+1) x.2,0) + U (-C.cochain.d (i+1) x.2,0) = 0 := by
    rw [← map_add]
    refine Eq.trans (congrArg U ?_) (map_zero U)
    exact Prod.ext (add_neg_cancel _) (zero_add 0)
  have h₁ : V (0,x.2) + V (x.1,0) = V x := by
    rw [← map_add]
    exact congrArg V (Prod.ext (zero_add x.1) (add_zero x.2))
  change (U (C.cochain.d (i+1) x.2,0) + V (0,x.2)) +
    (U (-C.cochain.d (i+1) x.2,0) + V (x.1,0)) = V x
  rw [add_add_add_comm,h₀,zero_add,h₁]

#print axioms literalKFreeFoldCross_contract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
