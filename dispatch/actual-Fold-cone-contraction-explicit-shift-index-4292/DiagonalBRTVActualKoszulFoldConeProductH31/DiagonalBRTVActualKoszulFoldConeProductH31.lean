import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProduct31
import HigherReconstruction.DiagonalBRTVFoldUpperConeInverse31

/-! Both strict epsilon actions on the native cone are the genuine two
diagonal Fold actions, including the minus sign on the shifted source. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem foldKoszulConeOut_h31 :
    (foldKoszulConeOut31 f).comp (foldTotalH31 (nativeKoszulCone31 f)) =
      (foldUpperConeOperator31 (foldTotalH31 A) (foldTotalH31 B) 0).comp (foldKoszulConeOut31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldKoszulConeOut31 f (foldTotalH31 (nativeKoszulCone31 f)
      (foldTotalIn31 (nativeKoszulCone31 f) i x)) =
    foldUpperConeOperator31 (foldTotalH31 A) (foldTotalH31 B) 0 (foldKoszulConeOut31 f
      (foldTotalIn31 (nativeKoszulCone31 f) i x))
  rw [foldTotalH_on31,foldKoszulConeOut_on31,foldKoszulConeOut_on31]
  change (foldTotalIn31 B (target i (-1)) (B.action.h i x.1),
      foldTotalIn31 A (target i (-1)+1) (A.nativeKoszulShiftH31 1 i x.2)) =
    (foldTotalH31 B (foldTotalIn31 B i x.1) + 0, -(foldTotalH31 A (foldTotalIn31 A (i+1) x.2)))
  rw [foldTotalH_on31,foldTotalH_on31,add_zero]
  apply Prod.ext
  · rfl
  · change foldTotalIn31 A (target i (-1)+1)
      (degreeSign (P k I) 1 • castComponent A.base
          (show target (i+1) (-1)=target i (-1)+1 by rw [target_eq,target_eq]; omega)
        (A.action.h (i+1) x.2)) = _
    rw [show degreeSign (P k I) 1 = -1 by simp [degreeSign],
      neg_one_smul,map_neg,foldTotalIn_cast31]

#print axioms foldKoszulConeOut_h31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
