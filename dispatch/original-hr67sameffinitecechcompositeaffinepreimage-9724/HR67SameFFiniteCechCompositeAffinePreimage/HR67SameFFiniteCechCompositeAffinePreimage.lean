import HigherReconstruction.HR67SameFFiniteCechOriginalAffineSlotGeometry
import HigherReconstruction.HR67SameFActualAffineBaseOpenPullback

/-! Affine-preimage test for the authentic composite f ∘ j_I of each
original slot. The only named geometric input remains the binary
affine-intersection conclusion for the same separated morphism to
an affine base. This applies to every affine open of the same base,
not just a principal open or a fibre. Together with the verified
test for j_I itself it supplies the affine parts of [Stacks 01XC]. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechStructureSlot_composite_affinePreimage
    (f : X ⟶ Spec R)
    (affinePair : ∀ U V : X.Opens,
      (∃ A : CommRingCat.{u}, Nonempty (Spec A ≅ (U : Scheme))) →
      (∃ B : CommRingCat.{u}, Nonempty (Spec B ≅ (V : Scheme))) →
      ∃ C : CommRingCat.{u}, Nonempty (Spec C ≅ ((U ⊓ V : X.Opens) : Scheme)))
    {n : ℕ} (s : Intersection (nativeSameFFiniteAffineSize X) n)
    (W : (Spec R).Opens)
    (hW : ∃ B : CommRingCat.{u}, Nonempty (Spec B ≅ (W : Scheme))) :
    let U := nativeSameFFiniteCechStructureSlotOpen X s.val
    ∃ T : CommRingCat.{u}, Nonempty (Spec T ≅ ((U.ι ≫ f) ⁻¹ᵁ W).toScheme) := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s.val
  let A : CommRingCat.{u} := Γ(X, U)
  let a : R ⟶ A := nativeSameFOpenChartScalarCat f U
  let g : (U : Scheme) ⟶ Spec R := U.ι ≫ f
  obtain ⟨eY, hy⟩ := nativeSameFFiniteCechStructureSlot_composite_spec X affinePair f s
  obtain ⟨B, ⟨eW⟩⟩ := hW
  let b : R ⟶ B := nativeSameFOpenChartBaseRingMap (𝟙 (Spec R)) W eW
  have ha : eY.hom ≫ g = Spec.map a := (Category.assoc eY.hom U.ι f).symm.trans hy
  have hb : eW.hom ≫ W.ι = Spec.map b := by
    simpa only [Category.comp_id] using nativeSameFOpenChartToBase (𝟙 (Spec R)) W eW
  letI : Algebra R A := a.hom.toAlgebra
  letI : Algebra R B := b.hom.toAlgebra
  let T : CommRingCat.{u} := CommRingCat.of (A ⊗[R] B)
  obtain ⟨e, _⟩ := nativeSameFActualAffineBaseOpen_preimage_tensor g W a b eY eW ha hb
  exact ⟨T, ⟨e⟩⟩

#print axioms nativeSameFFiniteCechStructureSlot_composite_affinePreimage
end HigherReconstruction.D5ActualAffine
end
