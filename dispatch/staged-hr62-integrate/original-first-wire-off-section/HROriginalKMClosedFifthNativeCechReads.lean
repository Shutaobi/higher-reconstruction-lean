import HROriginalKMClosedFibreCechActualPairTest
import HROriginalKMClosedFirstRatioCartesian
import HROriginalKMClosedVLaurentReciprocalLine

/-! Every original κ-cover open meets the fifth normalization
component in an open containing its **one** common torus. Pulling
a pair section to that torus uses the actual pair universal lift.
On V₂∩V₃ this is restriction from the same exact right affine
branch by the reciprocal Laurent coordinate, no pair replacement. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedVSpecialization HROriginalKMClosedAdjacentVPair HROriginalKMOriginalFieldFibrePairs
open HROriginalKMSixArcPairPrincipal HROriginalKMAffineSpecRead
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance fifthClosedTorusPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

def fifthClosedTorusTest :
    (a : Option (Fin 5)) → (lineCommon K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) a)
  | none => lineLeft K ≫ closedFirstRatioComponentLeft K c i hi
  | some r => closedFirstRatioTorusMap K c i hi r

theorem fifthClosedTorusTest_over (a : Option (Fin 5)) :
    fifthClosedTorusTest K c i hi a ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a =
      closedFirstRatioTorusIncl K ≫ closedFirstRatioComponentToActualFibre K c i hi := by
  cases a with
  | none =>
    change (lineLeft K ≫ closedFirstRatioComponentLeft K c i hi) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) none =
      (lineLeft K ≫ lineInclude K false) ≫ closedFirstRatioComponentToActualFibre K c i hi
    rw [Category.assoc, Category.assoc, closedFirstRatioComponentToActualFibre_left]
  | some r => exact (closedFirstRatioTorusInflate K c i hi r).symm

theorem fifthClosedTorusTest_agrees (a b : Option (Fin 5)) :
    fifthClosedTorusTest K c i hi a ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a =
      fifthClosedTorusTest K c i hi b ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) b :=
  (fifthClosedTorusTest_over K c i hi a).trans (fifthClosedTorusTest_over K c i hi b).symm

def fifthClosedTorusPairRead (a b : Option (Fin 5)) :
    originalSixFieldPair K c i hi (residue c) a b →+* ClosedVReferenceTorus K :=
  (closedOrdinaryLaurentLineEquiv K).symm.toRingHom.comp
    (publishedClosedFibrePairTestRead K c i hi (fifthClosedTorusTest K c i hi a)
      (fifthClosedTorusTest K c i hi b) (fifthClosedTorusTest_agrees K c i hi a b))

private theorem fifthClosedTorusTest_right (r : Fin 5)
    (m : lineAffine K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some r))
    (h : lineInclude K true ≫ closedFirstRatioComponentToActualFibre K c i hi =
      m ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)) :
    lineRight K ≫ m = fifthClosedTorusTest K c i hi (some r) := by
  let inc := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)
  let F := closedFirstRatioComponentToActualFibre K c i hi
  letI : IsOpenImmersion inc := publishedCompletedNamedFibreChart_open K c i hi (residue c) (some r)
  apply (cancel_mono inc).mp
  calc
    (lineRight K ≫ m) ≫ inc = (lineRight K ≫ lineInclude K true) ≫ F := by
      simpa only [Category.assoc] using congrArg (fun t => lineRight K ≫ t) h.symm
    _ = closedFirstRatioTorusIncl K ≫ F := by
      exact congrArg (fun t => t ≫ F) (lineOverlap_agrees K).symm
    _ = _ := (fifthClosedTorusTest_over K c i hi (some r)).symm

theorem fifthClosedTorusPairTest_right :
    publishedClosedFibrePairTest K c i hi (fifthClosedTorusTest K c i hi (some 2))
      (fifthClosedTorusTest K c i hi (some 3)) (fifthClosedTorusTest_agrees K c i hi (some 2) (some 3)) =
    lineRight K ≫ closedFirstRatioVTwoVThreeCommon K c i hi := by
  apply (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) (some 2) (some 3)).hom_ext
  · rw [publishedClosedFibrePairTest_fst, Category.assoc, closedFirstRatioVTwoVThreeCommon_fst]
    exact (fifthClosedTorusTest_right K c i hi 2 (closedFirstRatioComponentRight K c i hi)
      (closedFirstRatioComponentToActualFibre_right K c i hi)).symm
  · rw [publishedClosedFibrePairTest_snd, Category.assoc, closedFirstRatioVTwoVThreeCommon_snd]
    exact (fifthClosedTorusTest_right K c i hi 3 (closedFirstRatioVThreeMap K c i hi)
      (closedFirstRatioComponentToActualFibre_VThree K c i hi)).symm

theorem fifthClosedTorusPairRead_right
    (x : originalSixFieldPair K c i hi (residue c) (some 2) (some 3)) :
    fifthClosedTorusPairRead K c i hi (some 2) (some 3) x =
      closedVReferenceNegative K (closedVTranslatedOverlapRead K c i hi x) := by
  let E := closedOrdinaryLaurentLineEquiv K
  let f := (closedOrdinaryPolynomialToLine K).comp (closedVTranslatedOverlapRead K c i hi)
  have he : closedFirstRatioVTwoVThreeCommon K c i hi = Spec.map (CommRingCat.ofHom f) := rfl
  have er : lineRight K = Spec.map (CommRingCat.ofHom (lineOtherRead K)) := rfl
  apply E.injective
  change E (E.symm ((nativeSpecMapRead (publishedClosedFibrePairTest K c i hi
      (fifthClosedTorusTest K c i hi (some 2)) (fifthClosedTorusTest K c i hi (some 3))
      (fifthClosedTorusTest_agrees K c i hi (some 2) (some 3)))).hom x)) = _
  rw [E.apply_symm_apply, fifthClosedTorusPairTest_right, he, er, nativeSpecMapRead_comp,
    nativeSpecMapRead_specMap, nativeSpecMapRead_specMap]
  change lineOtherRead K (closedOrdinaryPolynomialToLine K (closedVTranslatedOverlapRead K c i hi x)) =
    E (closedVReferenceNegative K (closedVTranslatedOverlapRead K c i hi x))
  have hE := DFunLike.congr_fun (closedOrdinaryLaurentLineEquiv_read K)
    (closedVReferenceNegative K (closedVTranslatedOverlapRead K c i hi x))
  have hn := DFunLike.congr_fun (closedOrdinaryLaurentToLine_neg K) (closedVTranslatedOverlapRead K c i hi x)
  exact (hE.trans hn).symm

#print axioms fifthClosedTorusTest_over
#print axioms fifthClosedTorusPairTest_right
#print axioms fifthClosedTorusPairRead_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
