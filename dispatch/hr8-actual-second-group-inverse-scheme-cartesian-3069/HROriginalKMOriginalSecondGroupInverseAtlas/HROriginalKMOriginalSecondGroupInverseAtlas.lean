import HROriginalKMOriginalSecondGroupCommon
import HROriginalKMRelativeOpenCoverCartesian

/-! The actual five-chart v part and the sixth Pu chart of the
original six-chart geometry are exact inverse images of the two
old first-wire opens. In particular the residual second map over
the *whole* Pu chart is the identity. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondGroupInverseAtlas

open W4Universal UniversalResidual HROriginalFirstRefinement HROriginalFirstWire
open HROriginalSecondToFirst HROriginalSecondSixthGlue HROriginalSecondGroupCommon
open OriginalRatioAmbient.HROriginalSecondVAtlasGlue OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
open HROriginalKMRelativeOpenCoverRanges HROriginalKMRelativeOpenCoverCartesian
universe u
variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] oldVDenseUToPu_open oldCommonToVAtlas_open

abbrev oldVGroup : Scheme.{u} := Spec (CommRingCat.of (FirstVProductCut K))
abbrev oldPuGroup : Scheme.{u} := Spec (CommRingCat.of (OldUPrincipal K))
abbrev groupCommon : Scheme.{u} := Spec (CommRingCat.of (OldVDenseU K))

abbrev oldGroups : Bool → Scheme.{u} := side (oldVGroup K) (oldPuGroup K)
abbrev newGroups : Bool → Scheme.{u} := side (vOriginalGlued K) (oldPuGroup K)

def oldGroupIncl : (b : Bool) → oldGroups K b ⟶ firstWire K
  | false => vIntoWire K
  | true => puIntoWire K

abbrev newGroupIncl (b : Bool) : newGroups K b ⟶ literalSixChartScheme K :=
  includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) b

def localGroupMap : (b : Bool) → newGroups K b ⟶ oldGroups K b
  | false => originalVGroupProjection K
  | true => 𝟙 _

omit [CharZero K] in
private theorem oldGroupIncl_open (b : Bool) : IsOpenImmersion (oldGroupIncl K b) := by
  cases b
  · exact vIntoWire_open K
  · exact puIntoWire_open K

private theorem newGroupIncl_open (b : Bool) : IsOpenImmersion (newGroupIncl K b) :=
  includeChart_open _ _ b

private theorem localGroupMap_reads (b : Bool) :
    newGroupIncl K b ≫ literalSixChartToFirst K = localGroupMap K b ≫ oldGroupIncl K b := by
  cases b
  · change includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false ≫ literalSixChartToFirst K =
      originalVGroupProjection K ≫ vIntoWire K
    rw [literalSixChartToFirst, descend_left]
    simp only [vAtlasToFirst, originalVGroupProjection, Category.assoc]
  · change literalSixChartIncl K none ≫ literalSixChartToFirst K = (𝟙 _) ≫ puIntoWire K
    rw [Category.id_comp, literalSixChartIncl_reads]
    rfl

private abbrev oldGroupPair : Bool → Bool → Scheme.{u}
  | false, false => oldVGroup K
  | true, true => oldPuGroup K
  | _, _ => groupCommon K

private abbrev newGroupPair : Bool → Bool → Scheme.{u}
  | false, false => vOriginalGlued K
  | true, true => oldPuGroup K
  | _, _ => groupCommon K

private def oldGroupFst : (a b : Bool) → oldGroupPair K a b ⟶ oldGroups K a
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => oldVDenseUToVWire K
  | true, false => oldVDenseUToPu K

private def newGroupFst : (a b : Bool) → newGroupPair K a b ⟶ newGroups K a
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => oldCommonToVAtlas K
  | true, false => oldVDenseUToPu K

private def oldGroupSnd : (a b : Bool) → oldGroupPair K a b ⟶ oldGroups K b
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => oldVDenseUToPu K
  | true, false => oldVDenseUToVWire K

private def newGroupSnd : (a b : Bool) → newGroupPair K a b ⟶ newGroups K b
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => oldVDenseUToPu K
  | true, false => oldCommonToVAtlas K

private def compareGroupPair : (a b : Bool) → newGroupPair K a b ⟶ oldGroupPair K a b
  | false, false => originalVGroupProjection K
  | true, true => 𝟙 _
  | false, true => 𝟙 _
  | true, false => 𝟙 _

private theorem monoOpen_selfPB {A X : Scheme.{u}} (j : A ⟶ X) [IsOpenImmersion j] :
    IsPullback (𝟙 A) (𝟙 A) j j := by
  refine openCartesian_of_range (𝟙 A) (𝟙 A) rfl ?_
  ext x
  constructor
  · intro _
    exact ⟨x, rfl⟩
  · intro _
    exact ⟨x, rfl⟩

private theorem pairedIdPB {A B : Scheme.{u}} (j : A ⟶ B) :
    IsPullback (𝟙 A) j j (𝟙 B) :=
  IsPullback.of_horiz_isIso ⟨(Category.id_comp j).trans (Category.comp_id j).symm⟩

omit [CharZero K] in
private theorem originalGroupPair_cartesian (a b : Bool) :
    IsPullback (oldGroupFst K a b) (oldGroupSnd K a b) (oldGroupIncl K a) (oldGroupIncl K b) := by
  cases a <;> cases b
  · letI := vIntoWire_open K
    exact monoOpen_selfPB (vIntoWire K)
  · exact originalOldGroup_common_pullback K
  · exact (originalOldGroup_common_pullback K).flip
  · letI := puIntoWire_open K
    exact monoOpen_selfPB (puIntoWire K)

private theorem newGroupFirst_cartesian (a b : Bool) :
    IsPullback (newGroupFst K a b) (compareGroupPair K a b)
      (localGroupMap K a) (oldGroupFst K a b) := by
  cases a <;> cases b
  · exact pairedIdPB (originalVGroupProjection K)
  · exact originalVGroup_common_pullback K
  · exact (pairedIdPB (oldVDenseUToPu K)).flip
  · exact pairedIdPB (𝟙 (oldPuGroup K))

private theorem newGroupSame (a b : Bool) :
    newGroupFst K a b ≫ newGroupIncl K a = newGroupSnd K a b ≫ newGroupIncl K b := by
  cases a <;> cases b
  · rfl
  · exact (literalSixChartCommonPullback K).w
  · exact (literalSixChartCommonPullback K).w.symm
  · rfl

def originalSecondGroupInverseAtlas : Data Bool (firstWire K) (literalSixChartScheme K) where
  oldChart := oldGroups K
  newChart := newGroups K
  oldIncl := oldGroupIncl K
  newIncl := newGroupIncl K
  oldIncl_open := oldGroupIncl_open K
  newIncl_open := newGroupIncl_open K
  localMap := localGroupMap K
  globalMap := literalSixChartToFirst K
  mapCommutes := localGroupMap_reads K
  coversNew := charts_cover (oldCommonToVAtlas K) (oldVDenseUToPu K)
  oldPair := oldGroupPair K
  newPair := newGroupPair K
  oldFst := oldGroupFst K
  oldSnd := oldGroupSnd K
  newFst := newGroupFst K
  newSnd := newGroupSnd K
  comparePair := compareGroupPair K
  oldCartesian := originalGroupPair_cartesian K
  firstPairCartesian := newGroupFirst_cartesian K
  newAgrees := newGroupSame K

theorem originalSecondOverV_isPullback :
    IsPullback (newGroupIncl K false) (originalVGroupProjection K) (literalSixChartToFirst K) (vIntoWire K) :=
  inverseCoverCartesian (originalSecondGroupInverseAtlas K) false

theorem originalSecondOverPu_isPullback :
    IsPullback (literalSixChartIncl K none) (𝟙 _) (literalSixChartToFirst K) (puIntoWire K) :=
  inverseCoverCartesian (originalSecondGroupInverseAtlas K) true

#print axioms originalSecondOverV_isPullback
#print axioms originalSecondOverPu_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondGroupInverseAtlas
