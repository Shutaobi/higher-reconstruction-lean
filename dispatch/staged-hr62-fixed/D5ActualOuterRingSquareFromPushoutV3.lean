import D5ActualChartOuterBaseEndPullback
import Mathlib.Algebra.Category.Ring.Constructions

/-! Convert the literal categorical ring pushout of an actual inverse
affine open into the existing outer base-change square. Both legs use
the exact ring maps of the specified scheme morphism and the given base
morphisms, not arbitrary coordinate identifications. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualOuterRingSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]

def ofIsPushout
    (g : Y ⟶ X) (W : X.Opens)
    (aX : B →+* chartRing (⊤ : X.Opens)) (aY : A →+* chartRing (⊤ : Y.Opens))
    (H : IsPushout
      (CommRingCat.ofHom (S := X.presheaf.obj (op W)) (nativeActualOpenBaseScalar aX W))
      (CommRingCat.ofHom (algebraMap B A))
      (g.app W)
      (CommRingCat.ofHom (S := Y.presheaf.obj (op (g ⁻¹ᵁ W))) (nativeActualOpenBaseScalar aY (g ⁻¹ᵁ W)))) :
    NativeActualOuterRingSquare g W aX aY := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra B R := (nativeActualOpenBaseScalar aX W).toAlgebra
  letI : Algebra R D := (g.app W).hom.toAlgebra
  let std := CommRingCat.isPushout_tensorProduct B R A
  let e : CommRingCat.of (R ⊗[B] A) ≅ D := std.isoIsPushout _ _ H
  have readR (r : R) : e.hom.hom (r ⊗ₜ[B] (1 : A)) = (g.app W).hom r := by
    have h := congrArg (fun q : CommRingCat.of R ⟶ D => q.hom r) (std.inl_isoIsPushout_hom _ _ H)
    exact h
  have readA (a : A) : e.hom.hom ((1 : R) ⊗ₜ[B] a) =
      nativeActualOpenBaseScalar aY (g ⁻¹ᵁ W) a := by
    have h := congrArg (fun q : CommRingCat.of A ⟶ D => q.hom a) (std.inr_isoIsPushout_hom _ _ H)
    exact h
  let e' : (R ⊗[B] A) ≃ₐ[R] D :=
    { e.commRingCatIsoToRingEquiv with
      commutes' := readR }
  exact ⟨e', readA⟩

def ofBaseFirstIsPushout
    (g : Y ⟶ X) (W : X.Opens)
    (aX : B →+* chartRing (⊤ : X.Opens)) (aY : A →+* chartRing (⊤ : Y.Opens))
    (H : IsPushout
      (CommRingCat.ofHom (algebraMap B A))
      (CommRingCat.ofHom (S := X.presheaf.obj (op W)) (nativeActualOpenBaseScalar aX W))
      (CommRingCat.ofHom (S := Y.presheaf.obj (op (g ⁻¹ᵁ W))) (nativeActualOpenBaseScalar aY (g ⁻¹ᵁ W)))
      (g.app W)) :
    NativeActualOuterRingSquare g W aX aY :=
  ofIsPushout g W aX aY H.flip

theorem reads_source
    {g : Y ⟶ X} {W : X.Opens}
    {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
    (C : NativeActualOuterRingSquare g W aX aY) :
    let R : CommRingCat.{u} := X.presheaf.obj (op W)
    let D : CommRingCat.{u} := nativeActualPullbackRing g W
    letI : Algebra B R := (nativeActualOpenBaseScalar aX W).toAlgebra
    letI : Algebra R D := (g.app W).hom.toAlgebra
    ∀ r : R, C.coordinate (r ⊗ₜ[B] (1 : A)) = (g.app W).hom r := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra B R := (nativeActualOpenBaseScalar aX W).toAlgebra
  letI : Algebra R D := (g.app W).hom.toAlgebra
  change ∀ r : R, C.coordinate (r ⊗ₜ[B] (1 : A)) = (g.app W).hom r
  exact C.coordinate.commutes

#print axioms ofIsPushout
#print axioms ofBaseFirstIsPushout
#print axioms reads_source
end HigherReconstruction.D5ActualAffine.NativeActualOuterRingSquare
end
