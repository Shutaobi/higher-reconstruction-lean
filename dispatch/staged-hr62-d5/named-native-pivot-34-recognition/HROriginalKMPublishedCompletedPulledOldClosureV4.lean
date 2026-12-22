import HROriginalKMPublishedCompletedPulledOldGraph
import HROriginalKMPublishedCompletedClosureUniversal
import HROriginalKMPublishedRawCompletedQuotientOverlap

/-! For the actual base change of the independently defined old closure
the 32 closed candidate charts and dense factor are constructed, not
assumed. Its map through the new schematic closure keeps the original
old closed graph and the new marked ambient projections. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted HROriginalKMIndependentOldRawAtlas
open HROriginalPublishedCompletedOverPolynomial
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawFrameCompletedAtlas
open HROriginalKMPrincipalRingScheme HROriginalKMArcSmoothCharts HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
attribute [local instance] oldKernelAmbientRing oldKernelDenseRing oldKernelCutRing

def publishedCompletedPulledOldClosureChart (a : OriginalPublishedFrameIndex) :
    completedClosureCandidateCut (publishedRawCompletedExtendedIdeal K c i hi a) ⟶
      PublishedCompletedPulledOldGraph K c i hi :=
  completedExtendedQuotientChartIncl K c i hi a ≫ (publishedCompletedPulledOldGraphIso K c i hi).hom

theorem publishedCompletedPulledOldClosureChart_cartesian (a : OriginalPublishedFrameIndex) :
    IsPullback (publishedCompletedPulledOldClosureChart K c i hi a)
      (completedClosureCandidateCutMap (publishedRawCompletedExtendedIdeal K c i hi a))
      (publishedCompletedPulledOldGraphToAmbient K c i hi) (completedOriginalAmbientIncl K c i hi a) := by
  let e := publishedRawCompletedExtendedQuotientSpecIso K c i hi a
  refine (publishedCompletedChart_over_completed_ambient K c i hi a).of_iso
    e (publishedCompletedPulledOldGraphIso K c i hi) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [publishedCompletedPulledOldClosureChart, completedExtendedQuotientChartIncl,
      Category.assoc]
    change publishedRawFrameCompletedIncl K c i hi a ≫ (publishedCompletedPulledOldGraphIso K c i hi).hom =
      e.hom ≫ e.inv ≫ publishedRawFrameCompletedIncl K c i hi a ≫ (publishedCompletedPulledOldGraphIso K c i hi).hom
    rw [Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (publishedRawCompletedExtendedQuotientSpecIso_ambient K c i hi a).symm
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (publishedCompletedPulledOldGraphIso_ambient K c i hi).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

theorem publishedCompletedPulledOldClosureChart_old (a : OriginalPublishedFrameIndex) :
    publishedCompletedPulledOldClosureChart K c i hi a ≫ publishedCompletedPulledOldGraphToOld K c i hi =
      exactSpecMap (publishedRawCompletedExtendedQuotientFromOld K c i hi a) ≫ independentOldRawChartIncl K a := by
  let e := publishedRawCompletedExtendedQuotientSpecIso K c i hi a
  calc
    _ = e.inv ≫ (publishedRawFrameCompletedIncl K c i hi a ≫
        publishedIndependentCompletedForgetToOld K c i hi) := by
      simp only [publishedCompletedPulledOldClosureChart, completedExtendedQuotientChartIncl,
        Category.assoc, publishedCompletedPulledOldGraphIso_old]
      rfl
    _ = e.inv ≫ (publishedRawFrameCompletedToOld K c i hi a ≫ independentOldRawChartIncl K a) := by
      have hOld : publishedRawFrameCompletedIncl K c i hi a ≫
          publishedIndependentCompletedForgetToOld K c i hi =
          publishedRawFrameCompletedToOld K c i hi a ≫ independentOldRawChartIncl K a :=
        (publishedRawFrameCompleted_inverse_image K c i hi a).w
      exact congrArg (fun g => e.inv ≫ g) hOld
    _ = _ := by
      have h : e.hom ≫ exactSpecMap (publishedRawCompletedExtendedQuotientFromOld K c i hi a) =
          publishedRawFrameCompletedToOld K c i hi a :=
        publishedRawCompletedExtendedQuotientSpecIso_old K c i hi a
      rw [← h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]

def publishedCompletedPulledOldClosureCandidate :
    PublishedCompletedClosureCandidate K c i hi (publishedCompletedPulledOldGraphToAmbient K c i hi) where
  ideal := publishedRawCompletedExtendedIdeal K c i hi
  chart := publishedCompletedPulledOldClosureChart K c i hi
  cartesian := publishedCompletedPulledOldClosureChart_cartesian K c i hi

def publishedCompletedPulledOldClosureDenseFactor :
    (publishedCompletedDySourceOpen K c i hi : Scheme.{u}) ⟶ PublishedCompletedPulledOldGraph K c i hi :=
  (publishedCompletedDySourceOpen K c i hi).ι ≫ (publishedCompletedPulledOldGraphIso K c i hi).hom

theorem publishedCompletedPulledOldClosureDenseFactor_ambient :
    publishedCompletedPulledOldClosureDenseFactor K c i hi ≫ publishedCompletedPulledOldGraphToAmbient K c i hi =
      (publishedCompletedDySourceOpen K c i hi).ι ≫ publishedCompletedIntoAmbient K c i hi := by
  rw [publishedCompletedPulledOldClosureDenseFactor, Category.assoc, publishedCompletedPulledOldGraphIso_ambient]

theorem publishedCompletedPulledOldClosure_unique_comparison
    (disk : FormalDiskRegular_032C_0AFS.{u}) (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u}) (tag07PX : G_Ring_07PX.{u})
    (tag0AH2 : RegularCompletion_0AH2.{u}) (tag07C1 : RegularBaseChange_07C1.{u})
    (tag0H7S : RegularAscends_0H7S.{u}) (tag00NP : RegularLocalDomain_00NP.{u}) :
    ∃! h : publishedIndependentCompleted K c i hi ⟶ PublishedCompletedPulledOldGraph K c i hi,
      h ≫ publishedCompletedPulledOldGraphToAmbient K c i hi = publishedCompletedIntoAmbient K c i hi ∧
      (publishedCompletedDySourceOpen K c i hi).ι ≫ h = publishedCompletedPulledOldClosureDenseFactor K c i hi :=
  publishedCompletedClosure_universal_on_actual_dy (publishedCompletedPulledOldClosureCandidate K c i hi)
    (publishedCompletedPulledOldClosureDenseFactor K c i hi) (publishedCompletedPulledOldClosureDenseFactor_ambient K c i hi)
    disk poly tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP

#print axioms publishedCompletedPulledOldClosureChart_cartesian
#print axioms publishedCompletedPulledOldClosureChart_old
#print axioms publishedCompletedPulledOldClosureDenseFactor_ambient
#print axioms publishedCompletedPulledOldClosure_unique_comparison
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
