import Mathlib.Algebra.Category.Ring.Constructions

/-!
Typed ring-level uses of the already pinned CommRingCat tensor
pushout.  These helpers keep ring maps explicit for the two local
base changes and their true principal opens.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorUniversalTools
universe u
variable (R S E : Type u) [CommRing R] [CommRing S] [CommRing E] [Algebra R S] [Algebra R E]

def tensorLeftRing : S →+* S ⊗[R] E := Algebra.TensorProduct.includeLeftRingHom
def tensorRightRing : E →+* S ⊗[R] E := (Algebra.TensorProduct.includeRight : E →ₐ[R] S ⊗[R] E).toRingHom

theorem tensorRing_pushout :
    IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap R E))
      (CommRingCat.ofHom (tensorLeftRing R S E)) (CommRingCat.ofHom (tensorRightRing R S E)) :=
  IsPushout.of_isColimit (CommRingCat.pushoutCoconeIsColimit R S E)

theorem tensorRing_same_scalar :
    (tensorLeftRing R S E).comp (algebraMap R S) = (tensorRightRing R S E).comp (algebraMap R E) :=
  congrArg (fun φ => φ.hom) (tensorRing_pushout R S E).w

variable {P : Type u} [CommRing P]

theorem tensorRingHom_ext (F G : S ⊗[R] E →+* P)
    (hL : F.comp (tensorLeftRing R S E) = G.comp (tensorLeftRing R S E))
    (hR : F.comp (tensorRightRing R S E) = G.comp (tensorRightRing R S E)) : F = G := by
  have h : CommRingCat.ofHom F = CommRingCat.ofHom G := (tensorRing_pushout R S E).hom_ext
    (congrArg CommRingCat.ofHom hL) (congrArg CommRingCat.ofHom hR)
  exact congrArg (fun φ => φ.hom) h

variable (a : S →+* P) (b : E →+* P)
variable (h : a.comp (algebraMap R S) = b.comp (algebraMap R E))

def tensorRingLift : S ⊗[R] E →+* P :=
  ((tensorRing_pushout R S E).desc (CommRingCat.ofHom a) (CommRingCat.ofHom b) (congrArg CommRingCat.ofHom h)).hom

theorem tensorRingLift_left :
    (tensorRingLift R S E a b h).comp (tensorLeftRing R S E) = a :=
  congrArg (fun φ => φ.hom) ((tensorRing_pushout R S E).inl_desc
    (CommRingCat.ofHom a) (CommRingCat.ofHom b) (congrArg CommRingCat.ofHom h))

theorem tensorRingLift_right :
    (tensorRingLift R S E a b h).comp (tensorRightRing R S E) = b :=
  congrArg (fun φ => φ.hom) ((tensorRing_pushout R S E).inr_desc
    (CommRingCat.ofHom a) (CommRingCat.ofHom b) (congrArg CommRingCat.ofHom h))

#print axioms tensorRing_pushout
#print axioms tensorRing_same_scalar
#print axioms tensorRingHom_ext
#print axioms tensorRingLift_left
#print axioms tensorRingLift_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorUniversalTools
