import HROriginalKMNativeSpecPushout
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Restrict

/-! The inverse image of an actual affine open of the affine base
under the given affine chart is the native open cut. Its Spec model
uses the tensor product of the two actual base algebras. The two
projections identify the literal preimage scheme, not a closed
fibre or a new choice of an open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
open scoped TensorProduct
universe u

theorem nativeSameFActualAffineBaseOpen_preimage_tensor
    {Y : Scheme.{u}} {R A B : CommRingCat.{u}}
    (g : Y ⟶ Spec R) (W : (Spec R).Opens) (a : R ⟶ A) (b : R ⟶ B)
    (eY : Spec A ≅ Y) (eW : Spec B ≅ (W : Scheme))
    (ha : eY.hom ≫ g = Spec.map a) (hb : eW.hom ≫ W.ι = Spec.map b) :
    letI : Algebra R A := a.hom.toAlgebra
    letI : Algebra R B := b.hom.toAlgebra
    let T : CommRingCat.{u} := CommRingCat.of (A ⊗[R] B)
    let iY : A ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
    let iW : B ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
    ∃ e : Spec T ≅ (g ⁻¹ᵁ W).toScheme,
      e.hom ≫ (g ⁻¹ᵁ W).ι = Spec.map iY ≫ eY.hom ∧
      e.hom ≫ (g ∣_ W) = Spec.map iW ≫ eW.hom := by
  letI : Algebra R A := a.hom.toAlgebra
  letI : Algebra R B := b.hom.toAlgebra
  let T : CommRingCat.{u} := CommRingCat.of (A ⊗[R] B)
  let iY : A ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let iW : B ⟶ T := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have h₀ : IsPushout a b iY iW := CommRingCat.isPushout_tensorProduct R A B
  have h₁ : IsPullback (Spec.map iY) (Spec.map iW) (Spec.map a) (Spec.map b) :=
    (nativeSpec_of_ring_pushout h₀).flip
  have h₂ : IsPullback (Spec.map iY ≫ eY.hom) (Spec.map iW ≫ eW.hom) g W.ι := by
    refine h₁.of_iso (Iso.refl _) eY eW (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp]
    · simp only [Iso.refl_hom, Category.id_comp]
    · simpa only [Iso.refl_hom, Category.comp_id] using ha.symm
    · simpa only [Iso.refl_hom, Category.comp_id] using hb.symm
  have hW : IsPullback (g ⁻¹ᵁ W).ι (g ∣_ W) g W.ι :=
    (isPullback_morphismRestrict g W).flip
  exact ⟨h₂.isoIsPullback _ _ hW, h₂.isoIsPullback_hom_fst _ _ hW,
    h₂.isoIsPullback_hom_snd _ _ hW⟩

#print axioms nativeSameFActualAffineBaseOpen_preimage_tensor
end HigherReconstruction.D5ActualAffine
end
