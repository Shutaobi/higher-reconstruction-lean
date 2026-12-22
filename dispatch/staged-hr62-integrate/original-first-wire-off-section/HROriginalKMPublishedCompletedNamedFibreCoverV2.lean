import D5ActualOriginalChartFibreNative
import HROriginalKMPublishedCompletedSixAtlas
import HROriginalKMNativeBaseChangeAtlasCartesian

/-! The exact field fibre of the independent completed original contraction.
Glue the six true field-tensor squares over its fixed published open cover.
The actual two projections are Cartesian by all-test-scheme descent, without
an arbitrary HasPullback instance for schemes. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMNativeBaseChangeAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {F : Type u} [Field F] (ρ : Local.BaseRing c →+* F)

local notation "πc" => publishedIndependentCompletedContraction K c i hi
local notation "pρ" => exactSpecMap ρ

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

def publishedCompletedNamedFibreData : ChartData (publishedCompletedSixCover K c i hi) πc pρ where
  chart := publishedCompletedNamedFibreChart K c i hi ρ
  old := publishedCompletedNamedFibreChart_toCompleted K c i hi ρ
  scalar := publishedCompletedNamedFibreChart_toField K c i hi ρ
  localCartesian := publishedCompletedNamedFibreChart_local_isPullback K c i hi ρ

local notation "Dρ" => publishedCompletedNamedFibreData K c i hi ρ

abbrev publishedCompletedFieldFibre : Scheme.{u} := nativeBaseChanged Dρ

abbrev publishedCompletedFieldFibre_toGraph : publishedCompletedFieldFibre K c i hi ρ ⟶
    publishedIndependentCompleted K c i hi := nativeBaseChangeToOld Dρ

abbrev publishedCompletedFieldFibre_toField : publishedCompletedFieldFibre K c i hi ρ ⟶
    Spec (CommRingCat.of F) := nativeBaseChangeToBase Dρ

theorem publishedCompletedFieldFibre_isPullback :
    IsPullback (publishedCompletedFieldFibre_toGraph K c i hi ρ) (publishedCompletedFieldFibre_toField K c i hi ρ)
      πc pρ := nativeBaseChange_isPullback Dρ

def publishedCompletedNamedFibreChartIncl (a : Option (Fin 5)) :
    publishedCompletedNamedFibreChart K c i hi ρ a ⟶ publishedCompletedFieldFibre K c i hi ρ :=
  nativeBaseChangeChartIncl Dρ a

theorem publishedCompletedNamedFibreChartIncl_reads_field (a : Option (Fin 5)) :
    publishedCompletedNamedFibreChartIncl K c i hi ρ a ≫ publishedCompletedFieldFibre_toField K c i hi ρ =
      publishedCompletedNamedFibreChart_toField K c i hi ρ a :=
  nativeBaseChangeToBase_reads Dρ a

theorem publishedCompletedNamedFibreChart_isPullback (a : Option (Fin 5)) :
    IsPullback (publishedCompletedNamedFibreChartIncl K c i hi ρ a)
      (publishedCompletedNamedFibreChart_toCompleted K c i hi ρ a)
      (publishedCompletedFieldFibre_toGraph K c i hi ρ) (publishedCompletedSixIncl K c i hi a) :=
  nativeBaseChangeChart_actualPullback Dρ a

theorem publishedCompletedNamedFibreChart_open (a : Option (Fin 5)) :
    IsOpenImmersion (publishedCompletedNamedFibreChartIncl K c i hi ρ a) :=
  nativeBaseChangeChartIncl_open Dρ a

theorem publishedCompletedNamedFibreChart_cover (x : publishedCompletedFieldFibre K c i hi ρ) :
    ∃ (a : Option (Fin 5)) (y : publishedCompletedNamedFibreChart K c i hi ρ a),
      (publishedCompletedNamedFibreChartIncl K c i hi ρ a).base y = x :=
  nativeBaseChangeChart_cover Dρ x

def publishedCompletedNamedFibreCover : Scheme.OpenCover.{0} (publishedCompletedFieldFibre K c i hi ρ) :=
  nativeBaseChangeOpenCover Dρ

#print axioms publishedCompletedFieldFibre_isPullback
#print axioms publishedCompletedNamedFibreChart_local_isPullback
#print axioms publishedCompletedNamedFibreChartIncl_reads_field
#print axioms publishedCompletedNamedFibreChart_isPullback
#print axioms publishedCompletedNamedFibreChart_open
#print axioms publishedCompletedNamedFibreChart_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
