import HROriginalKMPublishedCompletedClosureNoRegularityInputs
import HROriginalKMPublishedCompletedPulledOldClosure
import HROriginalKMPublishedCompletedClosureActualDyGraph

/-! No new assumption is introduced for the actual independent old
closure pullback, or for the literal graph over the original lower
D(dy). The two comparison formulations now require neither the
original eight named regularity theorems nor a replacement of R_c. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompletedPulledOldClosure_unique_comparison_withoutRegularityInputs :
    ∃! h : publishedIndependentCompleted K c i hi ⟶ PublishedCompletedPulledOldGraph K c i hi,
      h ≫ publishedCompletedPulledOldGraphToAmbient K c i hi = publishedCompletedIntoAmbient K c i hi ∧
      (publishedCompletedDySourceOpen K c i hi).ι ≫ h = publishedCompletedPulledOldClosureDenseFactor K c i hi :=
  publishedCompletedClosure_universal_withoutRegularityInputs (publishedCompletedPulledOldClosureCandidate K c i hi)
    (publishedCompletedPulledOldClosureDenseFactor K c i hi)
    (publishedCompletedPulledOldClosureDenseFactor_ambient K c i hi)

variable {K c i hi} {Z : Scheme.{u}} {j : Z ⟶ completedOriginalAmbient K c i hi}
theorem publishedCompletedClosure_over_literal_Dy_graph_withoutRegularityInputs
    (C : PublishedCompletedClosureCandidate K c i hi j)
    (v : (originalCompletedDyTargetOpen K c : Scheme.{u}) ⟶ Z)
    (hv : v ≫ j = publishedCompletedDyGraph K c i hi) :
    ∃! h : publishedIndependentCompleted K c i hi ⟶ Z,
      h ≫ j = publishedCompletedIntoAmbient K c i hi ∧
      publishedCompletedDyGraphToSource K c i hi ≫ h = v := by
  let p := publishedIndependentCompletedContraction K c i hi
  let D := originalCompletedDyTargetOpen K c
  letI : IsIso (p ∣_ D) := publishedCompletedContraction_Dy_restrict_isIso K c i hi
  let w : (publishedCompletedDySourceOpen K c i hi : Scheme.{u}) ⟶ Z := (p ∣_ D) ≫ v
  have hw : w ≫ j = (publishedCompletedDySourceOpen K c i hi).ι ≫ publishedCompletedIntoAmbient K c i hi := by
    change ((p ∣_ D) ≫ v) ≫ j = _
    rw [Category.assoc, hv, ← publishedCompletedDyGraphToSource_ambient]
    change (p ∣_ D) ≫ (inv (p ∣_ D) ≫ (publishedCompletedDySourceOpen K c i hi).ι) ≫
      publishedCompletedIntoAmbient K c i hi = _
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
  obtain ⟨h, hh, _⟩ := publishedCompletedClosure_universal_withoutRegularityInputs C w hw
  letI : Mono j := publishedCompletedClosureCandidate_mono C
  refine ⟨h, ⟨hh.1, ?_⟩, ?_⟩
  · change (inv (p ∣_ D) ≫ (publishedCompletedDySourceOpen K c i hi).ι) ≫ h = v
    rw [Category.assoc, hh.2]
    change inv (p ∣_ D) ≫ (p ∣_ D) ≫ v = v
    exact IsIso.inv_hom_id_assoc _ _
  · intro g hg
    exact (cancel_mono j).mp (hg.1.trans hh.1.symm)

#print axioms publishedCompletedPulledOldClosure_unique_comparison_withoutRegularityInputs
#print axioms publishedCompletedClosure_over_literal_Dy_graph_withoutRegularityInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
