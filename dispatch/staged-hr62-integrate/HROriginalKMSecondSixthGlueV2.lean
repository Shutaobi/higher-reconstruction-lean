import HROriginalKMSecondVAtlasCommonGlued
import HROriginalKMSecondToFirst

/-!
The sixth original Pu chart attaches to the genuine v-side scheme
over the same actual v/sixth common open. All six maps to the
literal first original graph agree with the local coefficient maps.
This constructs the specified six-chart scheme. Comparison with
the full sixteen original standard frames, the arc, and the
completion of the affine contraction target remain separate.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthGlue

open W4Universal UniversalResidual
open HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondToFirst HROriginalSecondPivotCommon
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem oldVDenseUToPu_open : IsOpenImmersion (oldVDenseUToPu K) := by
  letI := commonVPu_toPu_open K
  rw [← oldVDenseUToOriginalCommon_reads_u K]
  infer_instance

attribute [local instance] oldVDenseUToPu_open oldCommonToVAtlas_open

def vAtlasToFirst : vOriginalGlued K ⟶ firstWire K :=
  vOriginalToOld K ≫ (oldVCutIso K).hom ≫ vIntoWire K

theorem vAtlasToFirst_reads (r : Fin 5) :
    vOriginalIncl K r ≫ vAtlasToFirst K = chartToFirst K (some r) := by
  unfold vAtlasToFirst
  rw [← Category.assoc, vOriginalToOld_reads]
  rfl

theorem sixthAttach_common_same_first :
    oldCommonToVAtlas K ≫ vAtlasToFirst K = oldVDenseUToPu K ≫ chartToFirst K none := by
  rw [oldCommonToVAtlas, Category.assoc, vAtlasToFirst_reads]
  exact original_common_same_first_map K 0

abbrev literalSixChartScheme : Scheme.{u} := glued (oldCommonToVAtlas K) (oldVDenseUToPu K)

def literalSixChartToFirst : literalSixChartScheme K ⟶ firstWire K :=
  descend (oldCommonToVAtlas K) (oldVDenseUToPu K) (vAtlasToFirst K) (chartToFirst K none)
    (sixthAttach_common_same_first K)

def literalSixChartIncl : (q : Option (Fin 5)) → chart K q ⟶ literalSixChartScheme K
  | none => includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) true
  | some r => vOriginalIncl K r ≫ includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false

theorem literalSixChartIncl_open (q : Option (Fin 5)) : IsOpenImmersion (literalSixChartIncl K q) := by
  cases q with
  | none => exact includeChart_open _ _ true
  | some r =>
    letI := vOriginalIncl_open K r
    letI := includeChart_open (oldCommonToVAtlas K) (oldVDenseUToPu K) false
    change IsOpenImmersion (vOriginalIncl K r ≫ includeChart _ _ false)
    infer_instance

theorem literalSixChartIncl_reads (q : Option (Fin 5)) :
    literalSixChartIncl K q ≫ literalSixChartToFirst K = chartToFirst K q := by
  cases q with
  | none => exact descend_right _ _ _ _ _
  | some r =>
    simp only [literalSixChartIncl, literalSixChartToFirst, Category.assoc, descend_left, vAtlasToFirst_reads]

theorem literalSixChartCover (x : literalSixChartScheme K) :
    ∃ (q : Option (Fin 5)) (z : chart K q), (literalSixChartIncl K q).base z = x := by
  obtain ⟨b, y, hy⟩ := charts_cover (oldCommonToVAtlas K) (oldVDenseUToPu K) x
  cases b with
  | false =>
    obtain ⟨r, z, hz⟩ := vOriginalCover K y
    refine ⟨some r, z, ?_⟩
    rw [literalSixChartIncl, Scheme.comp_base_apply]
    exact (congrArg (fun t : vOriginalGlued K =>
      (includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false).base t) hz).trans hy
  | true =>
    exact ⟨none, y, hy⟩

theorem literalSixChartCommonPullback :
    IsPullback (oldCommonToVAtlas K) (oldVDenseUToPu K)
      (includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false)
      (includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) true) :=
  exact_intersection _ _

#print axioms oldVDenseUToPu_open
#print axioms sixthAttach_common_same_first
#print axioms literalSixChartIncl_open
#print axioms literalSixChartIncl_reads
#print axioms literalSixChartCover
#print axioms literalSixChartCommonPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthGlue
