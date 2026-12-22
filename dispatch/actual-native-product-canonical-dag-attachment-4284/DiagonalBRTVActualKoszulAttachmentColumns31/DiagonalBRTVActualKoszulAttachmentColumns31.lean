import HigherReconstruction.DiagonalBRTVActualKoszulCone31
import HigherReconstruction.DiagonalBRTVActualKoszulProd31

/-! Extract the two literal columns of a true strict K arrow into a
native cone. The second column is the prescribed attachment into
A[1]; its differential and epsilon have the actual shifted signs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B E : KoszulBounded31 F} {f : A ⟶ B} (b : E ⟶ nativeKoszulCone31 f)

def nativeKoszulAttFirst31 (i : ℤ) : E.base.cochain.X i →ₗ[P k I] B.base.cochain.X i :=
  (LinearMap.fst _ _ _).comp (b.val.app i)

def nativeKoszulAttSecond31 (i : ℤ) : E.base.cochain.X i →ₗ[P k I] A.base.cochain.X (i+1) :=
  (LinearMap.snd _ _ _).comp (b.val.app i)

theorem nativeKoszulAttFirst_d31 (i : ℤ) (x : E.base.cochain.X i) :
    B.base.cochain.d i (nativeKoszulAttFirst31 b i x) +
      f.val.app (i+1) (nativeKoszulAttSecond31 b i x) =
    nativeKoszulAttFirst31 b (i+1) (E.base.cochain.d i x) :=
  congrArg Prod.fst (b.val.comm i x)

theorem nativeKoszulAttSecond_d31 (i : ℤ) (x : E.base.cochain.X i) :
    -A.base.cochain.d (i+1) (nativeKoszulAttSecond31 b i x) =
      nativeKoszulAttSecond31 b (i+1) (E.base.cochain.d i x) :=
  congrArg Prod.snd (b.val.comm i x)

theorem nativeKoszulAttFirst_h31 (i : ℤ) (x : E.base.cochain.X i) :
    nativeKoszulAttFirst31 b (target i (-1)) (E.action.h i x) =
      B.action.h i (nativeKoszulAttFirst31 b i x) :=
  congrArg Prod.fst (b.property i x)

theorem nativeKoszulAttSecond_h31 (i : ℤ) (x : E.base.cochain.X i) :
    nativeKoszulAttSecond31 b (target i (-1)) (E.action.h i x) =
      A.nativeKoszulShiftH31 1 i (nativeKoszulAttSecond31 b i x) :=
  congrArg Prod.snd (b.property i x)

theorem nativeKoszulAttSecond_hmix31 (i : ℤ) (x : E.base.cochain.X i) :
    castComponent A.base (postDegree i (-1))
      (nativeKoszulAttSecond31 b (target i (-1)) (E.action.h i x)) +
    castComponent A.base (preDegree i (-1))
      (A.action.h (i+1) (nativeKoszulAttSecond31 b i x)) = 0 := by
  rw [nativeKoszulAttSecond_h31]
  let e : target (i+1) (-1) = target i (-1)+1 := by simp only [target_eq]; omega
  change castComponent A.base (postDegree i (-1))
      (degreeSign (P k I) 1 • castComponent A.base e
        (A.action.h (i+1) (nativeKoszulAttSecond31 b i x))) +
    castComponent A.base (preDegree i (-1))
      (A.action.h (i+1) (nativeKoszulAttSecond31 b i x)) = 0
  rw [map_smul,castComponent_trans,show degreeSign (P k I) 1 = -1 by simp [degreeSign],neg_one_smul]
  exact neg_add_cancel _

#print axioms nativeKoszulAttFirst_d31
#print axioms nativeKoszulAttSecond_d31
#print axioms nativeKoszulAttFirst_h31
#print axioms nativeKoszulAttSecond_hmix31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
