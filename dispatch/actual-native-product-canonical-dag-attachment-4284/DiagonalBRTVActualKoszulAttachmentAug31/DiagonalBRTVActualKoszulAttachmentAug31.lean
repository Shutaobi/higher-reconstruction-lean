import HigherReconstruction.DiagonalBRTVActualKoszulAttachmentAction31

/-! The original augmentation f extends across the true triangular
attachment by minus the first column of the same strict cone arrow.
Both d and epsilon are checked literally, yielding a strict K map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B E : KoszulBounded31 F} {f : A ⟶ B} (b : E ⟶ nativeKoszulCone31 f)

def nativeKoszulAttAug31 : nativeKoszulAtt31 b ⟶ B :=
  ⟨{app := fun i => (f.val.app i).comp (LinearMap.fst _ _ _) -
      (nativeKoszulAttFirst31 b i).comp (LinearMap.snd _ _ _)
    comm := by
      intro i x
      change B.base.cochain.d i (f.val.app i x.1 - nativeKoszulAttFirst31 b i x.2) =
        f.val.app (i+1) (A.base.cochain.d i x.1 + nativeKoszulAttSecond31 b i x.2) -
          nativeKoszulAttFirst31 b (i+1) (E.base.cochain.d i x.2)
      rw [map_sub,f.val.comm,map_add,← nativeKoszulAttFirst_d31]
      abel},
   by
     intro i x
     change f.val.app (target i (-1)) (A.action.h i x.1) -
         nativeKoszulAttFirst31 b (target i (-1)) (E.action.h i x.2) =
       B.action.h i (f.val.app i x.1 - nativeKoszulAttFirst31 b i x.2)
     rw [map_sub,f.property,nativeKoszulAttFirst_h31]⟩

theorem nativeKoszulAttAug_read31 (i : ℤ) (x : (nativeKoszulAtt31 b).base.cochain.X i) :
    (nativeKoszulAttAug31 b).val.app i x =
      f.val.app i x.1 - nativeKoszulAttFirst31 b i x.2 := rfl

#print axioms nativeKoszulAttAug31
#print axioms nativeKoszulAttAug_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
