import D5ActualAffineTargetTensorTransfer
import D5ActualContractionGammaHomNaturality

/-! A specified actual contraction square and its affine target tensor
comparison identify the new contraction's true appTop map. Only the
old appTop is known invertible; no normality or Stein-factor claim on
the new base change is assumed. The Γ comparison must read the actual
structure map on 1⊗r, not just be an abstract algebra isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]

theorem nativeActualContractionGamma_targetTensorTransfer
    (π : X ⟶ Spec R) (π' : Y ⟶ Spec S) (g : Y ⟶ X) (ρ : R ⟶ S)
    (square : g ≫ π = π' ≫ Spec.map ρ) (oldTop : IsIso π.appTop)
    (bR : B →+* R) (aS : A →+* S)
    (bΓ : B →+* chartRing (⊤ : X.Opens)) (aΓ : A →+* chartRing (⊤ : Y.Opens))
    (oldBase : ∀ b : B, nativeActualContractionGammaHom π (bR b) = bΓ b)
    (newBase : ∀ a : A, nativeActualContractionGammaHom π' (aS a) = aΓ a)
    (target :
      letI : Algebra B R := bR.toAlgebra
      letI : Algebra A S := aS.toAlgebra
      (A ⊗[B] R) ≃ₐ[A] S)
    (targetReads :
      letI : Algebra B R := bR.toAlgebra
      ∀ r : R, target ((1 : A) ⊗ₜ[B] r) = ρ.hom r)
    (sections :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
      letI : Algebra B RX := bΓ.toAlgebra
      letI : Algebra A RY := aΓ.toAlgebra
      (A ⊗[B] RX) ≃ₐ[A] RY)
    (sectionsRead :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      letI : Algebra B RX := bΓ.toAlgebra
      ∀ x : RX, sections ((1 : A) ⊗ₜ[B] x) = g.appTop.hom x) :
    let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
    letI : Algebra A S := aS.toAlgebra
    letI : Algebra A RY := aΓ.toAlgebra
    ∃ e : S ≃ₐ[A] RY, ∀ r : S, e r = nativeActualContractionGammaHom π' r := by
  let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B R := bR.toAlgebra
  letI : Algebra A S := aS.toAlgebra
  letI : Algebra B RX := bΓ.toAlgebra
  letI : Algebra A RY := aΓ.toAlgebra
  let old : R ≃ₐ[B] RX :=
    { nativeActualContractionGammaEquivOfTop π oldTop with commutes' := oldBase }
  let actual : S →ₐ[A] RY :=
    { nativeActualContractionGammaHom π' with commutes' := newBase }
  have reads (r : R) : actual (target ((1 : A) ⊗ₜ[B] r)) = sections ((1 : A) ⊗ₜ[B] old r) := by
    rw [targetReads, sectionsRead]
    exact (nativeActualContractionGammaHom_natural π π' g ρ square r).symm
  let new := nativeActualAffineTargetTensorTransfer target sections old
  exact ⟨new, fun r => (nativeActualAffineTargetTensorTransfer_reads target sections old actual reads r).symm⟩

theorem nativeActualContraction_appTop_isIso_ofGammaRingEquiv
    (π : X ⟶ Spec R) (e : R ≃+* X.presheaf.obj (op (⊤ : X.Opens)))
    (reads : ∀ r : R, e r = nativeActualContractionGammaHom π r) :
    IsIso π.appTop := by
  let iso := e.toCommRingCatIso
  have hi : (Scheme.ΓSpecIso R).inv ≫ π.appTop = iso.hom := by
    ext r
    exact (reads r).symm
  have heq : π.appTop = (Scheme.ΓSpecIso R).hom ≫ iso.hom := by
    calc
      _ = (Scheme.ΓSpecIso R).hom ≫ ((Scheme.ΓSpecIso R).inv ≫ π.appTop) := by simp
      _ = _ := congrArg ((Scheme.ΓSpecIso R).hom ≫ ·) hi
  rw [heq]
  infer_instance

#print axioms nativeActualContractionGamma_targetTensorTransfer
#print axioms nativeActualContraction_appTop_isIso_ofGammaRingEquiv
end HigherReconstruction.D5ActualAffine
end
