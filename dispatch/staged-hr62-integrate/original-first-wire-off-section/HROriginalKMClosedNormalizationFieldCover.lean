import HROriginalKMClosedNormalizationFieldSchemeLift

/-! Coverage by the five actual marked P¹ maps, at arbitrary
field-valued tests on the literal affine closed-fibre atlas. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMOriginalFieldFibrePairs
open HROriginalPublishedNamedFibre HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualClosedFibreChartFieldCoverRing (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfaceWhole K a) i hi (residue c)

private theorem closedOuterZeroAxis_read (P : ClosedVPivotPoly K) :
    closedVActualLeftBranch K c i hi 0 (closedVActualPolynomialRead K c i hi 0 P) =
      closedVAxisRead K (closedVOuterKilledAxis 0) 0 P :=
  closedVActualBranchRead_poly K c i hi 0 (closedVAxisRead K false 0) (closedVLeftAxis_kills K 0) P

private theorem closedOuterFourAxis_read (P : ClosedVPivotPoly K) :
    closedVActualRightBranch K c i hi 3 (closedVActualPolynomialRead K c i hi 4 P) =
      closedVAxisRead K (closedVOuterKilledAxis 4) 0 P :=
  closedVActualBranchRead_poly K c i hi 4 (closedVAxisRead K true 0) (closedVRightAxis_kills K 3) P

theorem publishedClosedFibreFieldReadsThroughMarkedComponent {F : Type u} [Field F]
    (a : Option (Fin 5)) (m : originalSixFieldWhole K c i hi (residue c) a →+* F) :
    ∃ (j : Fin 5) (t : Spec (CommRingCat.of F) ⟶ markedP1 K),
      t ≫ closedVActualComponent K c i hi j =
        exactSpecMap m ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a := by
  cases a with
  | none =>
    let E := closedSixthFieldPolynomialEquiv K c i hi
    let q := m.comp E.symm.toRingHom
    have he : q.comp E.toRingHom = m := by
      apply RingHom.ext
      intro x
      change m (E.symm (E x)) = m x
      rw [E.symm_apply_apply]
    rw [←he]
    exact ⟨4,fieldFactorClosedFirstLeft K c i hi q⟩
  | some r =>
    fin_cases r
    · rcases actualClosedVOuterFieldFactor K c i hi 0 (Or.inl rfl) (closedVActualLeftBranch K c i hi 0)
        (closedVActualLeftBranch_surjective K c i hi 0) (closedOuterZeroAxis_read K c i hi) m with ⟨q,hq⟩ | ⟨q,hq⟩
      · rw [←hq]
        exact ⟨(0 : Fin 4).castSucc,fieldFactorClosedChainLeft K c i hi 0 q⟩
      · rw [←hq]
        exact ⟨4,fieldFactorClosedFirstTorus K c i hi 0 q⟩
    · rcases actualClosedVOriginFieldFactor K c i hi m with ⟨q,hq⟩ | ⟨q,hq⟩ | ⟨q,hq⟩
      · rw [←hq]
        exact ⟨(0 : Fin 4).castSucc,fieldFactorClosedChainRight K c i hi 0 q⟩
      · rw [←hq]
        exact ⟨(1 : Fin 4).castSucc,fieldFactorClosedChainLeft K c i hi 1 q⟩
      · rw [←hq]
        exact ⟨4,fieldFactorClosedFirstTorus K c i hi 1 q⟩
    · rcases actualClosedVTwoFieldFactor K c i hi m with ⟨q,hq⟩ | ⟨q,hq⟩ | ⟨q,hq⟩
      · rw [←hq]
        exact ⟨(2 : Fin 4).castSucc,fieldFactorClosedChainLeft K c i hi 2 q⟩
      · rw [←hq]
        exact ⟨(1 : Fin 4).castSucc,fieldFactorClosedChainRight K c i hi 1 q⟩
      · rw [←hq]
        exact ⟨4,fieldFactorClosedFirstTwo K c i hi q⟩
    · rcases actualClosedVThreeFieldFactor K c i hi m with ⟨q,hq⟩ | ⟨q,hq⟩ | ⟨q,hq⟩
      · rw [←hq]
        exact ⟨(2 : Fin 4).castSucc,fieldFactorClosedChainRight K c i hi 2 q⟩
      · rw [←hq]
        exact ⟨(3 : Fin 4).castSucc,fieldFactorClosedChainLeft K c i hi 3 q⟩
      · rw [←hq]
        exact ⟨4,fieldFactorClosedFirstThree K c i hi q⟩
    · rcases actualClosedVOuterFieldFactor K c i hi 4 (Or.inr rfl) (closedVActualRightBranch K c i hi 3)
        (closedVActualRightBranch_surjective K c i hi 3) (closedOuterFourAxis_read K c i hi) m with ⟨q,hq⟩ | ⟨q,hq⟩
      · rw [←hq]
        exact ⟨(3 : Fin 4).castSucc,fieldFactorClosedChainRight K c i hi 3 q⟩
      · rw [←hq]
        exact ⟨4,fieldFactorClosedFirstTorus K c i hi 4 q⟩

#print axioms publishedClosedFibreFieldReadsThroughMarkedComponent
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
