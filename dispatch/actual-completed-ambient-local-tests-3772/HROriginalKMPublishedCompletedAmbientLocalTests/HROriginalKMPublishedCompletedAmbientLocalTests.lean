import HROriginalKMPublishedCompletedAmbientFramePoint
import HROriginalKMSpecLocalTestOpenCover
import HROriginalKMAffineSpecRead

/-! Every local affine test of the actual completed ambient uses one
published frame and the literal five-variable evaluation. The forward
and backward read are morphisms, not just maps of prime points. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedAffineProduct HROriginalKMPrincipalRingScheme
open HROriginalRawAmbientFiveFactor HROriginalKMRawAllExactPullbacks
open HROriginalKMSpecLocalTestOpenCover HROriginalKMAffineSpecRead
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {A B : Type u} [CommRing A] [CommRing B]

theorem originalCompletedAmbientFramePoint_restrict (ρ : A →+* B)
    (a : OriginalPublishedFrameIndex) (p : Local.BaseRing c →+* A) (x : P1Slot → A) :
    exactSpecMap ρ ≫ originalCompletedAmbientFramePoint K c i hi a p x =
      originalCompletedAmbientFramePoint K c i hi a (ρ.comp p) (fun j => ρ (x j)) := by
  have h : ρ.comp (MvPolynomial.eval₂Hom p x) =
      MvPolynomial.eval₂Hom (ρ.comp p) (fun j => ρ (x j)) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
  rw [originalCompletedAmbientFramePoint, originalCompletedAmbientFramePoint, ← Category.assoc]
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem originalCompletedAmbient_hasFrame [IsLocalRing A]
    (g : Spec (CommRingCat.of A) ⟶ completedOriginalAmbient K c i hi) :
    ∃ (a : OriginalPublishedFrameIndex) (p : Local.BaseRing c →+* A) (x : P1Slot → A),
      originalCompletedAmbientFramePoint K c i hi a p x = g := by
  obtain ⟨a, v, hv⟩ := specLocalTest_factors_openCover (completedOriginalAmbientCover K c i hi) g
  let f : Spec (CommRingCat.of A) ⟶ completedAmbientLocal K c := v
  let q : CommRingCat.of (MvPolynomial P1Slot (Local.BaseRing c)) ⟶ CommRingCat.of A := nativeSpecMapRead f
  let p : Local.BaseRing c →+* A := q.hom.comp MvPolynomial.C
  let x : P1Slot → A := fun j => q.hom (MvPolynomial.X j)
  have he : MvPolynomial.eval₂Hom p x = q.hom := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp only [MvPolynomial.eval₂Hom_C, p, RingHom.comp_apply]
    · intro j
      simp only [MvPolynomial.eval₂Hom_X', x]
  have hcat : exactSpecMap (MvPolynomial.eval₂Hom p x) = f := by
    rw [he]
    change Spec.map q = f
    exact nativeSpecMap_from_read f
  refine ⟨a, p, x, ?_⟩
  rw [originalCompletedAmbientFramePoint, hcat]
  exact hv

#print axioms originalCompletedAmbientFramePoint_restrict
#print axioms originalCompletedAmbient_hasFrame
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
