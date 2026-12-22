import HROriginalKMNativePairFactorGeneric
import HROriginalKMClosedVChainBranchCartesian

/-! A field-valued test of a genuine original VV pair that
factors through a chain normalization component uses its true
adjacent native Laurent overlap. There is no V/sixth pair test
through any chain component. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre HROriginalKMClosedVSpecialization
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedChain_fieldTest_chart (j : Fin 4) {F : Type u} [Field F] (a : Option (Fin 5))
    (t : Spec (CommRingCat.of F) ⟶ markedP1 K)
    (g : Spec (CommRingCat.of F) ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) a)
    (h : t ≫ closedVChainBranchToActualFibre K c i hi j =
      g ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a) :
    a = some j.castSucc ∨ a = some j.succ := by
  by_cases hL : a = some j.castSucc
  · exact Or.inl hL
  by_cases hR : a = some j.succ
  · exact Or.inr hR
  let x : PrimeSpectrum F := ⟨⊥,Ideal.bot_prime⟩
  have hx : t.base x ∈ (closedVChainBranchToActualFibre K c i hi j).base ⁻¹'
      Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base := by
    refine ⟨g.base x,?_⟩
    exact (congrArg (fun u : Spec (CommRingCat.of F) ⟶ publishedCompletedFieldFibre K c i hi (residue c) => u.base x) h).symm
  rw [closedVChainBranch_other_inverseEmpty K c i hi j a hL hR] at hx
  exact hx.elim

theorem closedChain_actualPairTest_factor {W : Scheme.{u}} (j : Fin 4)
    (t : W ⟶ markedP1 K)
    (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) (some j.castSucc) (some j.succ))
    (h : t ≫ closedVChainBranchToActualFibre K c i hi j =
      q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some j.castSucc) (some j.succ) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some j.castSucc)) :
    ∃ v : W ⟶ lineCommon K, q = v ≫ closedVChainBranchCommonMap K c i hi j := by
  exact HigherReconstruction.HROriginalKMNativePairFactorGeneric.twoCartesianPairFactor
    (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) (some j.castSucc) (some j.succ))
    (lineChart_pair K) (closedVChainBranch_left_cartesian K c i hi j) (closedVChainBranch_right_cartesian K c i hi j)
    (closedVChainBranchCommonMap K c i hi j) (closedVChainBranchCommonMap_fst K c i hi j)
    (closedVChainBranchCommonMap_snd K c i hi j) t q h

#print axioms closedChain_fieldTest_chart
#print axioms closedChain_actualPairTest_factor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
