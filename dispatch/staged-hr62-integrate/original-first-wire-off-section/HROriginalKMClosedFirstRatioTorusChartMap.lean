import HROriginalKMClosedFirstRatioComponentScheme

/-! On any original fifth-component V chart, the restriction of the
fifth P¹'s common torus is the second projection of the original
sixth/V fibre overlap, not a newly defined affine point. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme
open HROriginalPublishedNamedFibre HROriginalKMClosedVSpecialization HROriginalKMOriginalFieldFibrePairs
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def closedFirstRatioTorusPairRead (r : Fin 5) : ClosedSixthMixedField K c i hi r →+* LineCommonRing K :=
  (closedOrdinaryLaurentToLine K).comp (closedSixthMixedFieldEquiv K c i hi r).toRingHom

def closedFirstRatioTorusToPair (r : Fin 5) :
    lineCommon K ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) none (some r) :=
  exactSpecMap (closedFirstRatioTorusPairRead K c i hi r)

theorem closedFirstRatioTorusToPair_fst (r : Fin 5) :
    closedFirstRatioTorusToPair K c i hi r ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) none (some r) =
      lineLeft K ≫ closedFirstRatioComponentLeft K c i hi := by
  let a : ClosedSixthField K c i hi →+* LineAffineRing K :=
    (closedOrdinaryPolynomialToLine K).comp (closedSixthFieldPolynomialEquiv K c i hi).toRingHom
  have h : (closedFirstRatioTorusPairRead K c i hi r).comp
      (originalSixFieldPairFst K c i hi (residue c) none (some r)) = (lineCommonRead K).comp a := by
    apply RingHom.ext
    intro x
    change closedOrdinaryLaurentToLine K (closedSixthMixedFieldEquiv K c i hi r
      (originalSixFieldPairFst K c i hi (residue c) none (some r) x)) =
      lineCommonRead K (closedOrdinaryPolynomialToLine K (closedSixthFieldPolynomialEquiv K c i hi x))
    rw [closedSixthMixedFieldEquiv_fst]
    exact DFunLike.congr_fun (closedOrdinaryLaurentToLine_pos K) _
  change exactSpecMap (closedFirstRatioTorusPairRead K c i hi r) ≫
    exactSpecMap (originalSixFieldPairFst K c i hi (residue c) none (some r)) =
    exactSpecMap (lineCommonRead K) ≫ exactSpecMap a
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

def closedFirstRatioTorusChartRead (r : Fin 5) : ClosedVField K c i hi r →+* LineCommonRing K :=
  (closedFirstRatioTorusPairRead K c i hi r).comp (originalSixFieldPairSnd K c i hi (residue c) none (some r))

def closedFirstRatioTorusMap (r : Fin 5) :
    lineCommon K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some r) :=
  exactSpecMap (closedFirstRatioTorusChartRead K c i hi r)

theorem closedFirstRatioTorusToPair_snd (r : Fin 5) :
    closedFirstRatioTorusToPair K c i hi r ≫ publishedCompletedNamedFibrePairSnd K c i hi (residue c) none (some r) =
      closedFirstRatioTorusMap K c i hi r := by
  change exactSpecMap (closedFirstRatioTorusPairRead K c i hi r) ≫
    exactSpecMap (originalSixFieldPairSnd K c i hi (residue c) none (some r)) =
    exactSpecMap (closedFirstRatioTorusChartRead K c i hi r)
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, closedFirstRatioTorusChartRead]

def closedFirstRatioTorusIncl : lineCommon K ⟶ markedP1 K := lineLeft K ≫ lineInclude K false

theorem closedFirstRatioTorusInflate (r : Fin 5) :
    closedFirstRatioTorusIncl K ≫ closedFirstRatioComponentToActualFibre K c i hi =
      closedFirstRatioTorusMap K c i hi r ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r) := by
  unfold closedFirstRatioTorusIncl
  rw [Category.assoc, closedFirstRatioComponentToActualFibre_left, ← Category.assoc,
    ← closedFirstRatioTorusToPair_fst, Category.assoc,
    (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) none (some r)).w,
    ← Category.assoc, closedFirstRatioTorusToPair_snd]

#print axioms closedFirstRatioTorusToPair_fst
#print axioms closedFirstRatioTorusToPair_snd
#print axioms closedFirstRatioTorusInflate
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
