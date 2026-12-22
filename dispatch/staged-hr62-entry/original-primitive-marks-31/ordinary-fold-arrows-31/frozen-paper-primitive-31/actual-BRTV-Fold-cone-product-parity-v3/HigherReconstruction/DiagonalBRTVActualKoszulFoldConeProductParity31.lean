import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProduct31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldParity31

/-! Exact source shift in the old Fold parity: opposite parity of the
source coordinates is built into the actual cone-product identification. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem foldKoszulConeOut_parity31 (p q : ℤ) (e : q%2=(p+1)%2) :
    (foldKoszulConeOut31 f).comp (foldParityProject31 (nativeKoszulCone31 f) p) =
      ((foldParityProject31 B p).prodMap (foldParityProject31 A q)).comp (foldKoszulConeOut31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldKoszulConeOut31 f (foldParityProject31 (nativeKoszulCone31 f) p
      (foldTotalIn31 (nativeKoszulCone31 f) i x)) =
    ((foldParityProject31 B p).prodMap (foldParityProject31 A q))
      (foldKoszulConeOut31 f (foldTotalIn31 (nativeKoszulCone31 f) i x))
  rw [foldParityProject_on31 (nativeKoszulCone31 f) p i x,foldKoszulConeOut_on31]
  change foldKoszulConeOut31 f (if i%2=p%2 then foldTotalIn31 (nativeKoszulCone31 f) i x else 0) =
    (foldParityProject31 B p (foldTotalIn31 B i x.1),foldParityProject31 A q (foldTotalIn31 A (i+1) x.2))
  rw [foldParityProject_on31,foldParityProject_on31]
  by_cases hi : i%2=p%2
  · have hj : (i+1)%2=q%2 := by omega
    rw [if_pos hi,if_pos hj,if_pos hi,foldKoszulConeOut_on31]
  · have hj : (i+1)%2≠q%2 := by omega
    rw [if_neg hi,if_neg hj,if_neg hi,map_zero]
    rfl

#print axioms foldKoszulConeOut_parity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
