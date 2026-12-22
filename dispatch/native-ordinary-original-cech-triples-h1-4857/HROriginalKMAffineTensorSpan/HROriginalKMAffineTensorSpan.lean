import HROriginalKMTensorUniversalTools
import HROriginalKMNativeSpecPushout
import HROriginalKMAffineSpecRead

/-! The tensor product for an explicitly given span of affine
rings. Its spectrum is the actual pullback of the same maps of
affine spectra, with the reversed categorical orientation read. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineTensorSpan
open HROriginalKMTensorUniversalTools HROriginalKMNativeSpecPushout HROriginalKMAffineSpecRead
universe u

structure TensorSpan {R P Q : CommRingCat.{u}} (f : R ⟶ P) (g : R ⟶ Q) where
  ring : CommRingCat.{u}
  left : P ⟶ ring
  right : Q ⟶ ring
  universal : IsPushout f g left right

def standardTensorSpan {R P Q : CommRingCat.{u}} (f : R ⟶ P) (g : R ⟶ Q) : TensorSpan f g := by
  letI : Algebra R P := f.hom.toAlgebra
  letI : Algebra R Q := g.hom.toAlgebra
  exact ⟨CommRingCat.of (P ⊗[R] Q),CommRingCat.ofHom (tensorLeftRing R P Q),
    CommRingCat.ofHom (tensorRightRing R P Q),tensorRing_pushout R P Q⟩

def specTensorSpan {R P Q : CommRingCat.{u}} (f : Spec P ⟶ Spec R) (g : Spec Q ⟶ Spec R) :
    TensorSpan (nativeSpecMapRead f) (nativeSpecMapRead g) :=
  standardTensorSpan (nativeSpecMapRead f) (nativeSpecMapRead g)

theorem specTensorSpan_pullback {R P Q : CommRingCat.{u}} (f : Spec P ⟶ Spec R) (g : Spec Q ⟶ Spec R) :
    IsPullback (Spec.map (specTensorSpan f g).left) (Spec.map (specTensorSpan f g).right) f g := by
  have H := (nativeSpec_of_ring_pushout (specTensorSpan f g).universal).flip
  rw [nativeSpecMap_from_read f,nativeSpecMap_from_read g] at H
  exact H

#print axioms specTensorSpan_pullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineTensorSpan
