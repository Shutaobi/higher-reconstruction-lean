import HigherReconstruction.DiagonalBRTVActualKoszulCylinderInterpolate31
import Mathlib.CategoryTheory.Quotient

/-! The quotient by actual strict K-linear homotopies of bounded
native K(P,F)-modules, and descent of their already constructed
first localization. The homotopies have the exact anti-ε identity
and signed degree −1 differential from the true finite cylinder. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k]

def nativeKoszulHomotopyRel31 (F : P k I) : HomRel (KoszulBounded31 F) :=
  fun A B f g =>
    ∃ η : Homogeneous A.base B.base (-1),
      (∀ i (x : A.base.cochain.X i), delta (-1) η i x = f.val.app i x - g.val.app i x) ∧
      (∀ i (x : A.base.cochain.X i), η (target i (-1)) (A.action.h i x) =
        -B.action.h (target i (-1)) (η i x))

abbrev NativeKoszulHomotopyCat31 (F : P k I) :=
  CategoryTheory.Quotient (nativeKoszulHomotopyRel31 F)

abbrev nativeKoszulHomotopyProjection31 (F : P k I) :
    KoszulBounded31 F ⥤ NativeKoszulHomotopyCat31 F :=
  CategoryTheory.Quotient.functor (nativeKoszulHomotopyRel31 F)

variable (F : P k I)

theorem nativeKoszul_q31_respects_homotopy31 {A B : KoszulBounded31 F} {f g : A ⟶ B}
    (h : nativeKoszulHomotopyRel31 F f g) : (q31 F).map f = (q31 F).map g := by
  obtain ⟨η,hD,hH⟩ := h
  exact nativeKoszul_homotopic_eq_after_q31 f g η hD hH

def nativeKoszulHomotopyToDerived31 : NativeKoszulHomotopyCat31 F ⥤ derived31 F :=
  CategoryTheory.Quotient.lift (nativeKoszulHomotopyRel31 F) (q31 F)
    (fun _ _ _ _ h => nativeKoszul_q31_respects_homotopy31 F h)

theorem nativeKoszulHomotopyToDerived_fac31 :
    nativeKoszulHomotopyProjection31 F ⋙ nativeKoszulHomotopyToDerived31 F = q31 F :=
  CategoryTheory.Quotient.lift_spec _ _ _

theorem nativeKoszulHomotopyToDerived_map31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (nativeKoszulHomotopyToDerived31 F).map ((nativeKoszulHomotopyProjection31 F).map f) =
      (q31 F).map f := rfl

#print axioms nativeKoszul_q31_respects_homotopy31
#print axioms nativeKoszulHomotopyToDerived31
#print axioms nativeKoszulHomotopyToDerived_fac31
#print axioms nativeKoszulHomotopyToDerived_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
