import HROriginalKMClosedNormalizationCechRemainder

/-! Read a genuine original chart section at the common torus of
the fifth marked component. Both source halves and all original
six chart restrictions use their true ΓSpec read maps. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMAffineSpecRead
open HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance fifthChartNativeSectionRing (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)
local instance fifthChartNativePairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

omit [CharZero K] in
private theorem nativeTorus_read_positive {A : Type u} [CommRing A] (p : A →+* Polynomial K) (x : A) :
    (closedOrdinaryLaurentLineEquiv K).symm
      ((nativeSpecMapRead (lineLeft K ≫ exactSpecMap ((closedOrdinaryPolynomialToLine K).comp p))).hom x) =
        closedVReferenceRead K (p x) := by
  let E := closedOrdinaryLaurentLineEquiv K
  apply E.injective
  change E (E.symm ((nativeSpecMapRead (lineLeft K ≫ exactSpecMap ((closedOrdinaryPolynomialToLine K).comp p))).hom x)) = _
  rw [E.apply_symm_apply, nativeSpecMapRead_comp]
  change (nativeSpecMapRead (Spec.map (CommRingCat.ofHom ((closedOrdinaryPolynomialToLine K).comp p))) ≫
    nativeSpecMapRead (Spec.map (CommRingCat.ofHom (lineCommonRead K)))).hom x = E (closedVReferenceRead K (p x))
  rw [nativeSpecMapRead_specMap,nativeSpecMapRead_specMap]
  have he := DFunLike.congr_fun (closedOrdinaryLaurentLineEquiv_read K) (closedVReferenceRead K (p x))
  have hp := DFunLike.congr_fun (closedOrdinaryLaurentToLine_pos K) (p x)
  exact (he.trans hp).symm

omit [CharZero K] in
private theorem nativeTorus_read_negative {A : Type u} [CommRing A] (p : A →+* Polynomial K) (x : A) :
    (closedOrdinaryLaurentLineEquiv K).symm
      ((nativeSpecMapRead (lineRight K ≫ exactSpecMap ((closedOrdinaryPolynomialToLine K).comp p))).hom x) =
        closedVReferenceNegative K (p x) := by
  let E := closedOrdinaryLaurentLineEquiv K
  apply E.injective
  change E (E.symm ((nativeSpecMapRead (lineRight K ≫ exactSpecMap ((closedOrdinaryPolynomialToLine K).comp p))).hom x)) = _
  rw [E.apply_symm_apply, nativeSpecMapRead_comp]
  change (nativeSpecMapRead (Spec.map (CommRingCat.ofHom ((closedOrdinaryPolynomialToLine K).comp p))) ≫
    nativeSpecMapRead (Spec.map (CommRingCat.ofHom (lineOtherRead K)))).hom x = E (closedVReferenceNegative K (p x))
  rw [nativeSpecMapRead_specMap,nativeSpecMapRead_specMap]
  have he := DFunLike.congr_fun (closedOrdinaryLaurentLineEquiv_read K) (closedVReferenceNegative K (p x))
  have hp := DFunLike.congr_fun (closedOrdinaryLaurentToLine_neg K) (p x)
  exact (he.trans hp).symm

def closedNativeFifthTorusChartSection (a : Option (Fin 5)) :
    originalSixFieldWhole K c i hi (residue c) a →+* ClosedVReferenceTorus K :=
  (closedOrdinaryLaurentLineEquiv K).symm.toRingHom.comp (nativeSpecMapRead (fifthClosedTorusTest K c i hi a)).hom

theorem closedNativeFifthTorusChartSection_sixth (x : originalSixFieldWhole K c i hi (residue c) none) :
    closedNativeFifthTorusChartSection K c i hi none x =
      closedVReferenceRead K (closedSixthFieldPolynomialEquiv K c i hi x) :=
  nativeTorus_read_positive K (closedSixthFieldPolynomialEquiv K c i hi).toRingHom x

private theorem fifthClosedTorusTest_at_two :
    fifthClosedTorusTest K c i hi (some 2) = lineRight K ≫ closedFirstRatioComponentRight K c i hi := by
  rw [←publishedClosedFibrePairTest_fst K c i hi (fifthClosedTorusTest K c i hi (some 2))
    (fifthClosedTorusTest K c i hi (some 3)) (fifthClosedTorusTest_agrees K c i hi (some 2) (some 3)),
    fifthClosedTorusPairTest_right, Category.assoc, closedFirstRatioVTwoVThreeCommon_fst]

private theorem fifthClosedTorusTest_at_three :
    fifthClosedTorusTest K c i hi (some 3) = lineRight K ≫ closedFirstRatioVThreeMap K c i hi := by
  rw [←publishedClosedFibrePairTest_snd K c i hi (fifthClosedTorusTest K c i hi (some 2))
    (fifthClosedTorusTest K c i hi (some 3)) (fifthClosedTorusTest_agrees K c i hi (some 2) (some 3)),
    fifthClosedTorusPairTest_right, Category.assoc, closedFirstRatioVTwoVThreeCommon_snd]

theorem closedNativeFifthTorusChartSection_two (x : ClosedVField K c i hi 2) :
    closedNativeFifthTorusChartSection K c i hi (some 2) x =
      closedVReferenceNegative K (closedVActualTranslatedTwo K c i hi x) := by
  unfold closedNativeFifthTorusChartSection
  rw [fifthClosedTorusTest_at_two]
  exact nativeTorus_read_negative K (closedVActualTranslatedTwo K c i hi) x

theorem closedNativeFifthTorusChartSection_three (x : ClosedVField K c i hi 3) :
    closedNativeFifthTorusChartSection K c i hi (some 3) x =
      closedVReferenceNegative K (closedVActualTranslatedThree K c i hi x) := by
  unfold closedNativeFifthTorusChartSection
  rw [fifthClosedTorusTest_at_three]
  exact nativeTorus_read_negative K (closedVActualTranslatedThree K c i hi) x

theorem closedNativeFifthTorusChartSection_v (r : Fin 5) (x : ClosedVField K c i hi r) :
    closedNativeFifthTorusChartSection K c i hi (some r) x = closedFirstRatioFromV K c i hi r x := by
  let E := closedOrdinaryLaurentLineEquiv K
  change E.symm ((nativeSpecMapRead (Spec.map (CommRingCat.ofHom (closedFirstRatioTorusChartRead K c i hi r)))).hom x) = _
  rw [nativeSpecMapRead_specMap]
  apply E.injective
  rw [E.apply_symm_apply]
  exact (DFunLike.congr_fun (closedOrdinaryLaurentLineEquiv_read K) (closedFirstRatioFromV K c i hi r x)).symm

theorem closedNativeFifthTorusPairRead_fst (a b : Option (Fin 5))
    (x : originalSixFieldWhole K c i hi (residue c) a) :
    fifthClosedTorusPairRead K c i hi a b (originalSixFieldPairFst K c i hi (residue c) a b x) =
      closedNativeFifthTorusChartSection K c i hi a x :=
  congrArg (closedOrdinaryLaurentLineEquiv K).symm (DFunLike.congr_fun
    (publishedClosedFibrePairTestRead_fst K c i hi (fifthClosedTorusTest K c i hi a)
      (fifthClosedTorusTest K c i hi b) (fifthClosedTorusTest_agrees K c i hi a b)) x)

theorem closedNativeFifthTorusPairRead_snd (a b : Option (Fin 5))
    (x : originalSixFieldWhole K c i hi (residue c) b) :
    fifthClosedTorusPairRead K c i hi a b (originalSixFieldPairSnd K c i hi (residue c) a b x) =
      closedNativeFifthTorusChartSection K c i hi b x :=
  congrArg (closedOrdinaryLaurentLineEquiv K).symm (DFunLike.congr_fun
    (publishedClosedFibrePairTestRead_snd K c i hi (fifthClosedTorusTest K c i hi a)
      (fifthClosedTorusTest K c i hi b) (fifthClosedTorusTest_agrees K c i hi a b)) x)

#print axioms closedNativeFifthTorusChartSection_sixth
#print axioms closedNativeFifthTorusChartSection_two
#print axioms closedNativeFifthTorusChartSection_three
#print axioms closedNativeFifthTorusChartSection_v
#print axioms closedNativeFifthTorusPairRead_fst
#print axioms closedNativeFifthTorusPairRead_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
