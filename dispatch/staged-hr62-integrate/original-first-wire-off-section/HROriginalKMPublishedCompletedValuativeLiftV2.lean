import HROriginalKMPublishedCompletedAmbientValuativeUnique
import HROriginalKMPublishedCompletedSpecLift
import D5GeoKMActualOriginalFiveValuationReframe

/-! The schematic valuative lifting property of the same original
completed graph and the same contraction arrow. A test ring is given
by an injective map into a field and the ordinary valuation dichotomy.
This assertion is not an installed Mathlib IsProper instance. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedAffineProduct HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead
open HROriginalRawAmbientFiveFactor HROriginalRawAmbientFiveFlip HROriginalRawFiveGenerators
open HROriginalPublishedIndependentCompleted HROriginalKMOriginalRawGraphIntoAmbient
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {V F : Type u} [CommRing V] [IsLocalRing V] [Field F]

theorem originalCompletedContraction_valuative_lift
    (ρ : V →+* F) (hinj : Function.Injective ρ)
    (valuation : ∀ x : F, x ≠ 0 → (∃ v : V, ρ v = x) ∨ (∃ v : V, ρ v = x⁻¹))
    (p : Local.BaseRing c →+* V)
    (g : Spec (CommRingCat.of F) ⟶ publishedIndependentCompleted K c i hi)
    (hbase : g ≫ publishedIndependentCompletedContraction K c i hi = exactSpecMap (ρ.comp p)) :
    ∃! w : Spec (CommRingCat.of V) ⟶ publishedIndependentCompleted K c i hi,
      w ≫ publishedIndependentCompletedContraction K c i hi = exactSpecMap p ∧ exactSpecMap ρ ≫ w = g := by
  let j := publishedCompletedIntoAmbient K c i hi
  let π := publishedIndependentCompletedContraction K c i hi
  obtain ⟨a, q, x, ha⟩ := originalCompletedAmbient_hasFrame K c i hi (g ≫ j)
  have hc : exactSpecMap q = exactSpecMap (ρ.comp p) := by
    calc
      _ = originalCompletedAmbientFramePoint K c i hi a q x ≫ completedOriginalAmbientToBase K c i hi :=
        (originalCompletedAmbientFramePoint_base K c i hi a q x).symm
      _ = (g ≫ j) ≫ completedOriginalAmbientToBase K c i hi :=
        congrArg (fun t : Spec (CommRingCat.of F) ⟶ completedOriginalAmbient K c i hi =>
          t ≫ completedOriginalAmbientToBase K c i hi) ha
      _ = exactSpecMap (ρ.comp p) := by
        change (g ≫ publishedCompletedIntoAmbient K c i hi) ≫ completedOriginalAmbientToBase K c i hi = _
        rw [Category.assoc, publishedCompletedIntoAmbient_reads_target, hbase]
  have hq : q = ρ.comp p :=
    congrArg (fun r : CommRingCat.of (Local.BaseRing c) ⟶ CommRingCat.of F => r.hom) (nativeSpecMap_injective hc)
  subst q
  obtain ⟨b, z, hnz, hz⟩ := actualOriginalFiveValuationReframe ρ valuation a x
  have hframe : originalCompletedAmbientFramePoint K c i hi a (ρ.comp p) x =
      originalCompletedAmbientFramePoint K c i hi b (ρ.comp p) (fun k => ρ (z k)) := by
    apply originalCompletedAmbientFramePoint_eq
    · intro k hm
      change actualFiveValuationMark a k = actualFiveValuationMark b k at hm
      exact ((hz k).trans (if_pos hm)).symm
    · intro k hm
      change actualFiveValuationMark a k ≠ actualFiveValuationMark b k at hm
      rw [hz k, if_neg hm, mul_inv_cancel₀ (hnz k hm)]
  let v : Spec (CommRingCat.of V) ⟶ completedAmbientLocal K c :=
    exactSpecMap (MvPolynomial.eval₂Hom p z)
  have h : g ≫ j = (exactSpecMap ρ ≫ v) ≫ completedOriginalAmbientIncl K c i hi b := by
    calc
      _ = originalCompletedAmbientFramePoint K c i hi a (ρ.comp p) x := ha.symm
      _ = originalCompletedAmbientFramePoint K c i hi b (ρ.comp p) (fun k => ρ (z k)) := hframe
      _ = exactSpecMap ρ ≫ originalCompletedAmbientFramePoint K c i hi b p z :=
        (originalCompletedAmbientFramePoint_restrict K c i hi ρ b p z).symm
      _ = _ := (Category.assoc _ _ _).symm
  obtain ⟨w, hw, _⟩ := originalCompletedSpecLift_through_actual_ambient_chart K c i hi
    (CommRingCat.ofHom ρ) hinj b g v h
  have hwBase : w ≫ π = exactSpecMap p :=
    hw.2.2.trans (markedAffineEval_base p z)
  refine ⟨w, ⟨hwBase, hw.2.1⟩, ?_⟩
  intro l hl
  letI : Mono j := publishedCompletedIntoAmbient_mono K c i hi
  apply (cancel_mono j).mp
  apply originalCompletedAmbient_localTest_unique K c i hi ρ hinj
  · change (l ≫ publishedCompletedIntoAmbient K c i hi) ≫ completedOriginalAmbientToBase K c i hi =
      (w ≫ publishedCompletedIntoAmbient K c i hi) ≫ completedOriginalAmbientToBase K c i hi
    simp only [Category.assoc, publishedCompletedIntoAmbient_reads_target]
    exact hl.1.trans hwBase.symm
  · have hgenW : exactSpecMap ρ ≫ w = g := hw.2.1
    change exactSpecMap ρ ≫ (l ≫ j) = exactSpecMap ρ ≫ (w ≫ j)
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun z : Spec (CommRingCat.of F) ⟶ publishedIndependentCompleted K c i hi =>
      z ≫ j) (hl.2.trans hgenW.symm)

#print axioms originalCompletedContraction_valuative_lift
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
