import HROriginalKMClosedNormalizationActualFieldFactors
import HROriginalKMClosedFibreActualComponentIncidence

/-! Turn the factorization through an actual affine component
quotient into a morphism to the already constructed marked
normalization line over the original closed fibre. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMOriginalFieldFibrePairs
open HROriginalPublishedNamedFibre HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

private theorem factorViaNativeAffine
    {A B U F : Type u} [CommRing A] [CommRing B] [CommRing U] [CommRing F]
    {Y Z : Scheme.{u}} (J : Spec (CommRingCat.of A) ⟶ Z) (P : Y ⟶ Z)
    (j : Spec (CommRingCat.of B) ⟶ Y) (e : U ≃+* B) (g : A →+* U) (q : U →+* F)
    (h : j ≫ P = exactSpecMap (e.toRingHom.comp g) ≫ J) :
    ∃ v : Spec (CommRingCat.of F) ⟶ Y, v ≫ P = exactSpecMap (q.comp g) ≫ J := by
  let l := q.comp e.symm.toRingHom
  have he : l.comp (e.toRingHom.comp g) = q.comp g := by
    apply RingHom.ext
    intro x
    change q (e.symm (e (g x))) = q (g x)
    rw [e.symm_apply_apply]
  refine ⟨exactSpecMap l ≫ j,?_⟩
  rw [Category.assoc,h,←Category.assoc]
  have hh : exactSpecMap l ≫ exactSpecMap (e.toRingHom.comp g) = exactSpecMap (q.comp g) := by
    simp only [exactSpecMap, ←Spec.map_comp, ←CommRingCat.ofHom_comp, he]
  rw [hh]

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
local instance actualClosedBranchFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

theorem closedVActualComponent_chain (j : Fin 4) :
    closedVActualComponent K c i hi j.castSucc = closedVChainBranchToActualFibre K c i hi j := by
  unfold closedVActualComponent
  rw [dif_pos (show j.castSucc.val < 4 from j.isLt)]
  rfl

theorem closedVActualComponent_firstRatio :
    closedVActualComponent K c i hi 4 = closedFirstRatioComponentToActualFibre K c i hi := by
  unfold closedVActualComponent
  rw [dif_neg (by decide)]

theorem fieldFactorClosedChainLeft {F : Type u} [Field F] (j : Fin 4) (q : Polynomial K →+* F) :
    ∃ t : Spec (CommRingCat.of F) ⟶ markedP1 K, t ≫ closedVActualComponent K c i hi j.castSucc =
      exactSpecMap (q.comp (closedVActualLeftBranch K c i hi j)) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc) := by
  rw [closedVActualComponent_chain]
  exact factorViaNativeAffine _ _ (lineInclude K false) (closedOrdinaryPolynomialLineEquiv K)
    (closedVActualLeftBranch K c i hi j) q (closedVChainBranchToActualFibre_left K c i hi j)

theorem fieldFactorClosedChainRight {F : Type u} [Field F] (j : Fin 4) (q : Polynomial K →+* F) :
    ∃ t : Spec (CommRingCat.of F) ⟶ markedP1 K, t ≫ closedVActualComponent K c i hi j.castSucc =
      exactSpecMap (q.comp (closedVActualRightBranch K c i hi j)) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.succ) := by
  rw [closedVActualComponent_chain]
  exact factorViaNativeAffine _ _ (lineInclude K true) (closedOrdinaryPolynomialLineEquiv K)
    (closedVActualRightBranch K c i hi j) q (closedVChainBranchToActualFibre_right K c i hi j)

theorem fieldFactorClosedFirstLeft {F : Type u} [Field F] (q : Polynomial K →+* F) :
    ∃ t : Spec (CommRingCat.of F) ⟶ markedP1 K, t ≫ closedVActualComponent K c i hi 4 =
      exactSpecMap (q.comp (closedSixthFieldPolynomialEquiv K c i hi).toRingHom) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) none := by
  rw [closedVActualComponent_firstRatio]
  exact factorViaNativeAffine _ _ (lineInclude K false) (closedOrdinaryPolynomialLineEquiv K)
    (closedSixthFieldPolynomialEquiv K c i hi).toRingHom q (closedFirstRatioComponentToActualFibre_left K c i hi)

theorem fieldFactorClosedFirstTwo {F : Type u} [Field F] (q : Polynomial K →+* F) :
    ∃ t : Spec (CommRingCat.of F) ⟶ markedP1 K, t ≫ closedVActualComponent K c i hi 4 =
      exactSpecMap (q.comp (closedVActualTranslatedTwo K c i hi)) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2) := by
  rw [closedVActualComponent_firstRatio]
  exact factorViaNativeAffine _ _ (lineInclude K true) (closedOrdinaryPolynomialLineEquiv K)
    (closedVActualTranslatedTwo K c i hi) q (closedFirstRatioComponentToActualFibre_right K c i hi)

theorem fieldFactorClosedFirstThree {F : Type u} [Field F] (q : Polynomial K →+* F) :
    ∃ t : Spec (CommRingCat.of F) ⟶ markedP1 K, t ≫ closedVActualComponent K c i hi 4 =
      exactSpecMap (q.comp (closedVActualTranslatedThree K c i hi)) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 3) := by
  rw [closedVActualComponent_firstRatio]
  exact factorViaNativeAffine _ _ (lineInclude K true) (closedOrdinaryPolynomialLineEquiv K)
    (closedVActualTranslatedThree K c i hi) q (closedFirstRatioComponentToActualFibre_VThree K c i hi)

theorem fieldFactorClosedFirstTorus {F : Type u} [Field F] (r : Fin 5) (q : ClosedVReferenceTorus K →+* F) :
    ∃ t : Spec (CommRingCat.of F) ⟶ markedP1 K, t ≫ closedVActualComponent K c i hi 4 =
      exactSpecMap (q.comp (closedFirstRatioFromV K c i hi r)) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r) := by
  rw [closedVActualComponent_firstRatio]
  have h : closedFirstRatioTorusChartRead K c i hi r =
      (closedOrdinaryLaurentToLine K).comp (closedFirstRatioFromV K c i hi r) := rfl
  rw [←closedOrdinaryLaurentLineEquiv_read] at h
  have he := closedFirstRatioTorusInflate K c i hi r
  change _ = exactSpecMap (closedFirstRatioTorusChartRead K c i hi r) ≫ _ at he
  rw [h] at he
  exact factorViaNativeAffine _ _ (closedFirstRatioTorusIncl K) (closedOrdinaryLaurentLineEquiv K)
    (closedFirstRatioFromV K c i hi r) q he

#print axioms fieldFactorClosedChainLeft
#print axioms fieldFactorClosedChainRight
#print axioms fieldFactorClosedFirstTorus
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
