import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProductD31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProductH31

/-! The native Fold of the exact K cone has the signed upper triangular
curved differential on the same two original folded carriers. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem foldKoszulConeOut_curved31 :
    (foldKoszulConeOut31 f).comp (foldTotalCurved31 (nativeKoszulCone31 f)) =
      (foldUpperConeOperator31 (foldTotalCurved31 A) (foldTotalCurved31 B) (foldTotalMap31 f)).comp
        (foldKoszulConeOut31 f) := by
  unfold foldTotalCurved31
  rw [LinearMap.comp_add,foldKoszulConeOut_d31,foldKoszulConeOut_h31,← LinearMap.add_comp]
  congr 1
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change (foldTotalD31 B x.1 + foldTotalMap31 f x.2) + (foldTotalH31 B x.1 + 0) =
      (foldTotalD31 B x.1 + foldTotalH31 B x.1) + foldTotalMap31 f x.2
    abel
  · change -(foldTotalD31 A x.2) + -(foldTotalH31 A x.2) =
      -(foldTotalD31 A x.2 + foldTotalH31 A x.2)
    abel

#print axioms foldKoszulConeOut_curved31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
