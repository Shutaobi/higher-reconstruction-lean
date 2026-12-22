import HROriginalKMClosedChainActualPairTestFactor
import HROriginalKMClosedNormalizationCechRemainder
import HROriginalKMNativeSpecAffineFactorZero

/-! Any actual field-valued pair test through one of the four chain
components kills the normalization remainder. The two native
projection reads constrain it to the correct adjacent pair. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent HROriginalKMOriginalFieldFibrePairs
open HROriginalKMSixArcPairPrincipal HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualChainCechFieldPair (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

private theorem chainOrderedAdjacent (j : Fin 4) (a b : Fin 5) (hab : a<b)
    (h₀ : a=j.castSucc ∨ a=j.succ) (h₁ : b=j.castSucc ∨ b=j.succ) :
    a=j.castSucc ∧ b=j.succ := by
  have o : j.castSucc < j.succ := Nat.lt_succ_self _
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · rw [h₀,h₁] at hab
    exact (lt_irrefl _ hab).elim
  · exact ⟨h₀,h₁⟩
  · rw [h₀,h₁] at hab
    exact (lt_asymm o hab).elim
  · rw [h₀,h₁] at hab
    exact (lt_irrefl _ hab).elim

theorem closedNativeActualRemainder_chain_field_vv (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections)
    {F : Type u} [Field F] (j : Fin 4) (a b : Fin 5) (hab : a<b)
    (m : originalSixFieldPair K c i hi (residue c) (some a) (some b) →+* F)
    (t : Spec (CommRingCat.of F) ⟶ markedP1 K)
    (h : t ≫ closedVChainBranchToActualFibre K c i hi j =
      exactSpecMap m ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some a) (some b) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some a)) :
    m ((closedNativeActualRemainder K c i hi z w.sections).vv a b hab) = 0 := by
  have hl := closedChain_fieldTest_chart K c i hi j (some a) t
    (exactSpecMap m ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some a) (some b))
    (by simpa only [Category.assoc] using h)
  have hr := closedChain_fieldTest_chart K c i hi j (some b) t
    (exactSpecMap m ≫ publishedCompletedNamedFibrePairSnd K c i hi (residue c) (some a) (some b))
    (by simpa only [Category.assoc] using h.trans (publishedClosedFibrePair_test_over_snd K c i hi (some a) (some b) (exactSpecMap m)))
  have el : a=j.castSucc ∨ a=j.succ := hl.imp Option.some.inj Option.some.inj
  have er : b=j.castSucc ∨ b=j.succ := hr.imp Option.some.inj Option.some.inj
  obtain ⟨ea,eb⟩ := chainOrderedAdjacent j a b hab el er
  subst a
  subst b
  obtain ⟨v,hv⟩ := closedChain_actualPairTest_factor K c i hi j t (exactSpecMap m) h
  let x := (closedNativeActualRemainder K c i hi z w.sections).vv j.castSucc j.succ hab
  have hx := closedNativeActualRemainder_chain K c i hi z n w j hab
  have hz : (nativeSpecMapRead (closedVChainBranchCommonMap K c i hi j)).hom x = 0 := by
    change (nativeSpecMapRead (Spec.map (CommRingCat.ofHom
        ((closedOrdinaryLaurentToLine K).comp (closedVChainPairTorus K c i hi j))))).hom x = 0
    rw [nativeSpecMapRead_specMap]
    change closedOrdinaryLaurentToLine K (closedVChainPairTorus K c i hi j x) = 0
    rw [show closedVChainPairTorus K c i hi j x = 0 from hx,map_zero]
  exact nativeSpecMapRead_zero_of_factor (CommRingCat.ofHom m) v (closedVChainBranchCommonMap K c i hi j) hv x hz

theorem closedNativeActualRemainder_chain_field_sixth_impossible
    {F : Type u} [Field F] (j : Fin 4) (a : Fin 5)
    (m : originalSixFieldPair K c i hi (residue c) (some a) none →+* F)
    (t : Spec (CommRingCat.of F) ⟶ markedP1 K)
    (h : t ≫ closedVChainBranchToActualFibre K c i hi j =
      exactSpecMap m ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some a) none ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some a)) : False := by
  have hr := closedChain_fieldTest_chart K c i hi j none t
    (exactSpecMap m ≫ publishedCompletedNamedFibrePairSnd K c i hi (residue c) (some a) none)
    (by simpa only [Category.assoc] using h.trans (publishedClosedFibrePair_test_over_snd K c i hi (some a) none (exactSpecMap m)))
  rcases hr with hr | hr <;> cases hr

#print axioms closedNativeActualRemainder_chain_field_vv
#print axioms closedNativeActualRemainder_chain_field_sixth_impossible
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
