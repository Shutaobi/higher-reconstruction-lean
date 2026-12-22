import D5ActualOriginalChartFibreNative
import HROriginalKMPublishedCompletedSixAtlas
import HROriginalKMLocalPullbackToGlobal
import HROriginalKMRelativeOpenCoverRanges

/-! The exact field fibre of the independent completed original
contraction has the same six named affine charts. The diagram uses
the actual completed contraction and the actual field test on its
target. The local rings are the completed-field squares furnished
by the existing chart fibre proof, not arbitrarily chosen models. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMLocalPullbackToGlobal HROriginalKMRelativeOpenCoverRanges
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {F : Type u} [Field F] (ρ : Local.BaseRing c →+* F)

local notation "πc" => publishedIndependentCompletedContraction K c i hi
local notation "pρ" => exactSpecMap ρ

abbrev publishedCompletedFieldFibre : Scheme.{u} := pullback πc pρ

abbrev publishedCompletedFieldFibre_toGraph : publishedCompletedFieldFibre K c i hi ρ ⟶
    publishedIndependentCompleted K c i hi := pullback.fst πc pρ

abbrev publishedCompletedFieldFibre_toField : publishedCompletedFieldFibre K c i hi ρ ⟶
    Spec (CommRingCat.of F) := pullback.snd πc pρ

theorem publishedCompletedFieldFibre_isPullback :
    IsPullback (publishedCompletedFieldFibre_toGraph K c i hi ρ) (publishedCompletedFieldFibre_toField K c i hi ρ)
      πc pρ :=
  IsPullback.of_hasPullback πc pρ

abbrev publishedCompletedNamedFibreChart (a : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (originalChartFieldFibreRing c (originalSixSurfaceWhole K a) i hi ρ))

abbrev publishedCompletedNamedFibreChart_toCompleted (a : Option (Fin 5)) :
    publishedCompletedNamedFibreChart K c i hi ρ a ⟶ completedSixChart K c i hi a :=
  originalChartFieldFibre_toCompleted c (originalSixSurfaceWhole K a) i hi ρ

abbrev publishedCompletedNamedFibreChart_toField (a : Option (Fin 5)) :
    publishedCompletedNamedFibreChart K c i hi ρ a ⟶ Spec (CommRingCat.of F) :=
  exactSpecMap (originalChartFieldFibre_scalar c (originalSixSurfaceWhole K a) i hi ρ)

theorem publishedCompletedNamedFibreChart_local_isPullback (a : Option (Fin 5)) :
    IsPullback (publishedCompletedNamedFibreChart_toCompleted K c i hi ρ a)
      (publishedCompletedNamedFibreChart_toField K c i hi ρ a)
      (publishedCompletedSixIncl K c i hi a ≫ πc) pρ := by
  rw [publishedCompletedSixIncl_reads_contraction]
  exact originalChartFieldFibre_completed_isPullback c (originalSixSurfaceWhole K a) i hi ρ

def publishedCompletedNamedFibreChartIncl (a : Option (Fin 5)) :
    publishedCompletedNamedFibreChart K c i hi ρ a ⟶ publishedCompletedFieldFibre K c i hi ρ :=
  chartToGlobalBaseChange (publishedCompletedFieldFibre_isPullback K c i hi ρ)
    (publishedCompletedNamedFibreChart_local_isPullback K c i hi ρ a)

theorem publishedCompletedNamedFibreChartIncl_reads_field (a : Option (Fin 5)) :
    publishedCompletedNamedFibreChartIncl K c i hi ρ a ≫ publishedCompletedFieldFibre_toField K c i hi ρ =
      publishedCompletedNamedFibreChart_toField K c i hi ρ a :=
  chartToGlobalBaseChange_reads_target _ _

theorem publishedCompletedNamedFibreChart_isPullback (a : Option (Fin 5)) :
    IsPullback (publishedCompletedNamedFibreChartIncl K c i hi ρ a)
      (publishedCompletedNamedFibreChart_toCompleted K c i hi ρ a)
      (publishedCompletedFieldFibre_toGraph K c i hi ρ) (publishedCompletedSixIncl K c i hi a) :=
  chartToGlobalBaseChange_isPullback _ _

theorem publishedCompletedNamedFibreChart_open (a : Option (Fin 5)) :
    IsOpenImmersion (publishedCompletedNamedFibreChartIncl K c i hi ρ a) := by
  letI := publishedCompletedSixIncl_open K c i hi a
  rw [← (publishedCompletedNamedFibreChart_isPullback K c i hi ρ a).isoPullback_hom_fst]
  infer_instance

theorem publishedCompletedNamedFibreChart_cover (x : publishedCompletedFieldFibre K c i hi ρ) :
    ∃ (a : Option (Fin 5)) (y : publishedCompletedNamedFibreChart K c i hi ρ a),
      (publishedCompletedNamedFibreChartIncl K c i hi ρ a).base y = x := by
  obtain ⟨a, y, hy⟩ := publishedCompletedSixCover_points K c i hi
    ((publishedCompletedFieldFibre_toGraph K c i hi ρ).base x)
  letI := publishedCompletedSixIncl_open K c i hi a
  have h : x ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi ρ a).base := by
    rw [range_real_left_pullback (publishedCompletedNamedFibreChart_isPullback K c i hi ρ a)]
    exact ⟨y, hy⟩
  obtain ⟨z, hz⟩ := h
  exact ⟨a, z, hz⟩

def publishedCompletedNamedFibreCover : Scheme.OpenCover.{0} (publishedCompletedFieldFibre K c i hi ρ) :=
  Scheme.Cover.mkOfCovers (Option (Fin 5)) (publishedCompletedNamedFibreChart K c i hi ρ)
    (publishedCompletedNamedFibreChartIncl K c i hi ρ) (publishedCompletedNamedFibreChart_cover K c i hi ρ)
    (publishedCompletedNamedFibreChart_open K c i hi ρ)

#print axioms publishedCompletedFieldFibre_isPullback
#print axioms publishedCompletedNamedFibreChart_local_isPullback
#print axioms publishedCompletedNamedFibreChartIncl_reads_field
#print axioms publishedCompletedNamedFibreChart_isPullback
#print axioms publishedCompletedNamedFibreChart_open
#print axioms publishedCompletedNamedFibreChart_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
