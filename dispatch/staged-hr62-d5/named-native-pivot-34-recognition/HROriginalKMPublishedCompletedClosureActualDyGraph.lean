import HROriginalKMPublishedCompletedClosureUniversal
import HROriginalKMPublishedCompletedDyGraph

/-! The same closure universal property phrased directly for the
literal graph over the original lower D(dy), using the verified
isomorphism of its original contraction restriction. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted
open HROriginalKMArcSmoothCharts HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable {Z : Scheme.{u}} {j : Z ⟶ completedOriginalAmbient K c i hi}

def publishedCompletedDyGraphToSource (K : Type u) [Field K] [CharZero K]
    (c i : K) (hi : i ^ 2 = -1) :
    (originalCompletedDyTargetOpen K c : Scheme.{u}) ⟶ publishedIndependentCompleted K c i hi := by
  letI := publishedCompletedContraction_Dy_restrict_isIso K c i hi
  exact inv ((publishedIndependentCompletedContraction K c i hi) ∣_ originalCompletedDyTargetOpen K c) ≫
    (publishedCompletedDySourceOpen K c i hi).ι

theorem publishedCompletedDyGraphToSource_ambient :
    publishedCompletedDyGraphToSource K c i hi ≫ publishedCompletedIntoAmbient K c i hi =
      publishedCompletedDyGraph K c i hi := by
  unfold publishedCompletedDyGraphToSource publishedCompletedDyGraph
  rw [Category.assoc]

theorem publishedCompletedClosure_universal_over_literal_Dy_graph
    (C : PublishedCompletedClosureCandidate K c i hi j)
    (v : (originalCompletedDyTargetOpen K c : Scheme.{u}) ⟶ Z)
    (hv : v ≫ j = publishedCompletedDyGraph K c i hi)
    (disk : FormalDiskRegular_032C_0AFS.{u}) (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u}) (tag07PX : G_Ring_07PX.{u})
    (tag0AH2 : RegularCompletion_0AH2.{u}) (tag07C1 : RegularBaseChange_07C1.{u})
    (tag0H7S : RegularAscends_0H7S.{u}) (tag00NP : RegularLocalDomain_00NP.{u}) :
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
  obtain ⟨h, hh, _⟩ := publishedCompletedClosure_universal_on_actual_dy C w hw disk poly
    tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP
  letI : Mono j := publishedCompletedClosureCandidate_mono C
  refine ⟨h, ⟨hh.1, ?_⟩, ?_⟩
  · change (inv (p ∣_ D) ≫ (publishedCompletedDySourceOpen K c i hi).ι) ≫ h = v
    rw [Category.assoc, hh.2]
    change inv (p ∣_ D) ≫ (p ∣_ D) ≫ v = v
    exact IsIso.inv_hom_id_assoc _ _
  · intro g hg
    exact (cancel_mono j).mp (hg.1.trans hh.1.symm)

#print axioms publishedCompletedDyGraphToSource_ambient
#print axioms publishedCompletedClosure_universal_over_literal_Dy_graph
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
