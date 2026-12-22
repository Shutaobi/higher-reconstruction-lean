import HROriginalKMClosedFifthActualPairTestFactor
import HROriginalKMClosedNormalizationCechFifthTorusRemainder
import HROriginalKMNativeSpecAffineFactorZero

/-! The fifth component kills all actual field-valued pair reads
of the normalized remainder. The translated V₂∩V₃ uses the whole
right affine chart, and the other original pairs use the one torus. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMOriginalFieldFibrePairs
open HROriginalKMSixArcPairPrincipal HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualFifthCechFieldPair (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

private theorem fifthActualTorusPairTest_zero (a b : Option (Fin 5))
    (x : originalSixFieldPair K c i hi (residue c) a b)
    (hx : fifthClosedTorusPairRead K c i hi a b x = 0) :
    (nativeSpecMapRead (fifthActualTorusPairTest K c i hi a b)).hom x = 0 := by
  let E := (closedOrdinaryLaurentLineEquiv K).symm
  apply E.injective
  change fifthClosedTorusPairRead K c i hi a b x = E 0
  exact hx.trans E.map_zero.symm

private theorem fifthActualRightPairTest_zero
    (x : originalSixFieldPair K c i hi (residue c) (some 2) (some 3))
    (hx : closedVTranslatedOverlapRead K c i hi x = 0) :
    (nativeSpecMapRead (closedFirstRatioVTwoVThreeCommon K c i hi)).hom x = 0 := by
  change (nativeSpecMapRead (Spec.map (CommRingCat.ofHom
    ((closedOrdinaryPolynomialToLine K).comp (closedVTranslatedOverlapRead K c i hi))))).hom x = 0
  rw [nativeSpecMapRead_specMap]
  change closedOrdinaryPolynomialToLine K (closedVTranslatedOverlapRead K c i hi x) = 0
  rw [hx,map_zero]

theorem closedNativeActualRemainder_fifth_field_vv (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections)
    {F : Type u} [Field F] (a b : Fin 5) (hab : a<b)
    (m : originalSixFieldPair K c i hi (residue c) (some a) (some b) →+* F)
    (t : Spec (CommRingCat.of F) ⟶ markedP1 K)
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      exactSpecMap m ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some a) (some b) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some a)) :
    m ((closedNativeActualRemainder K c i hi z w.sections).vv a b hab) = 0 := by
  by_cases hex : a=2 ∧ b=3
  · obtain ⟨ha,hb⟩ := hex
    subst a
    subst b
    obtain ⟨v,hv⟩ := fifthActualPair_factorVV_right K c i hi t (exactSpecMap m) h
    let x := (closedNativeActualRemainder K c i hi z w.sections).vv 2 3 hab
    have hx : closedVTranslatedOverlapRead K c i hi x = 0 :=
      closedNativeActualRemainder_fifth_right K c i hi z n w
    exact nativeSpecMapRead_zero_of_factor (CommRingCat.ofHom m) v (closedFirstRatioVTwoVThreeCommon K c i hi)
      hv x (fifthActualRightPairTest_zero K c i hi x hx)
  · obtain ⟨v,hv⟩ := fifthActualPair_factorVV_torus K c i hi a b hab hex t (exactSpecMap m) h
    let x := (closedNativeActualRemainder K c i hi z w.sections).vv a b hab
    exact nativeSpecMapRead_zero_of_factor (CommRingCat.ofHom m) v (fifthActualTorusPairTest K c i hi (some a) (some b))
      hv x (fifthActualTorusPairTest_zero K c i hi (some a) (some b) x
        (closedNativeActualRemainder_fifth_torus_vv K c i hi z n w a b hab))

theorem closedNativeActualRemainder_fifth_field_sixth (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections)
    {F : Type u} [Field F] (a : Fin 5)
    (m : originalSixFieldPair K c i hi (residue c) (some a) none →+* F)
    (t : Spec (CommRingCat.of F) ⟶ markedP1 K)
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      exactSpecMap m ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some a) none ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some a)) :
    m ((closedNativeActualRemainder K c i hi z w.sections).sixth a) = 0 := by
  obtain ⟨v,hv⟩ := fifthActualPair_factorSixth K c i hi a t (exactSpecMap m) h
  let x := (closedNativeActualRemainder K c i hi z w.sections).sixth a
  exact nativeSpecMapRead_zero_of_factor (CommRingCat.ofHom m) v (fifthActualTorusPairTest K c i hi (some a) none)
    hv x (fifthActualTorusPairTest_zero K c i hi (some a) none x
      (closedNativeActualRemainder_fifth_torus_sixth K c i hi z n w a))

#print axioms closedNativeActualRemainder_fifth_field_vv
#print axioms closedNativeActualRemainder_fifth_field_sixth
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
