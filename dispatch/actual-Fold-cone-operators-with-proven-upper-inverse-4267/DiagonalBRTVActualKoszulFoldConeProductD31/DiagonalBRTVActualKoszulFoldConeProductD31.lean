import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProduct31
import HigherReconstruction.DiagonalBRTVFoldUpperConeInverse31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldMap31

/-! Exact ordinary d block relation for the original cone, on actual
Fold injections; the right-hand source block uses the true +1 shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem foldKoszulConeOut_d31 :
    (foldKoszulConeOut31 f).comp (foldTotalD31 (nativeKoszulCone31 f)) =
      (foldUpperConeOperator31 (foldTotalD31 A) (foldTotalD31 B) (foldTotalMap31 f)).comp
        (foldKoszulConeOut31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldKoszulConeOut31 f (foldTotalD31 (nativeKoszulCone31 f)
      (foldTotalIn31 (nativeKoszulCone31 f) i x)) =
    foldUpperConeOperator31 (foldTotalD31 A) (foldTotalD31 B) (foldTotalMap31 f)
      (foldKoszulConeOut31 f (foldTotalIn31 (nativeKoszulCone31 f) i x))
  rw [foldTotalD_on31,foldKoszulConeOut_on31,foldKoszulConeOut_on31]
  change (foldTotalIn31 B (i+1) (B.base.cochain.d i x.1 + f.val.app (i+1) x.2),
      foldTotalIn31 A (i+1+1) (-(A.base.cochain.d (i+1) x.2))) =
    (foldTotalD31 B (foldTotalIn31 B i x.1) + foldTotalMap31 f (foldTotalIn31 A (i+1) x.2),
      -(foldTotalD31 A (foldTotalIn31 A (i+1) x.2)))
  rw [foldTotalD_on31,foldTotalD_on31,foldTotalMap_on31,map_add,map_neg]

#print axioms foldKoszulConeOut_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
