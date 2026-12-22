import HigherReconstruction.DiagonalBRTVCWOmegaNativePreActionsOnH31
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Fixed-target cohomology of the actual full singular Yoneda Hom
defines an honest ordinary functor on the native bounded category,
landing in the opposite of k-modules because the action is precomposition.
No general positive-arity cup product is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre

open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (H onH)
open BoundedSingularHom (cochain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (T : BoundedCoh R)

def nativeSYFixedHomH31 (q : ℤ) : BoundedCoh R ⥤ (ModuleCat.{u} k)ᵒᵖ where
  obj A := Opposite.op (ModuleCat.of k (H (cochain k A T) q))
  map {A B} f := (ModuleCat.ofHom (onH
    (preFullChain k (A:=A) (B:=B) (C:=T) (show Chain A.cochain B.cochain from f)) q)).op
  map_id A := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ordinaryPre_id_H31 k (A:=A) (T:=T) q x
  map_comp {A B C} f g := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (ordinaryPre_comp_H31 k (A:=A) (B:=B) (C:=C) (T:=T) f g q x).symm

theorem nativeSYFixedHomH31_map (q : ℤ) {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeSYFixedHomH31 k T q).map f =
      (ModuleCat.ofHom (onH
        (preFullChain k (A:=A) (B:=B) (C:=T) (show Chain A.cochain B.cochain from f)) q)).op :=
  rfl

#print axioms nativeSYFixedHomH31
#print axioms nativeSYFixedHomH31_map
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
