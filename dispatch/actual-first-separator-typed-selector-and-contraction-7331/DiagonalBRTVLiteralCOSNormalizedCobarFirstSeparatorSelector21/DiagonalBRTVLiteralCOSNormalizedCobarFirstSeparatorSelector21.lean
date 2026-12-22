import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSingletonQuotient21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorPairCoordinates21

/-! The first separator selector is the genuine coefficient in the
original clean-word coordinates. It annihilates the same singleton
image, and therefore descends to the actual quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def normalizedCobCleanCoeff21 (p : List (CleanBlock21 u)) : NormalizedBlockAlgebra21 k u →ₗ[k] k :=
  (coeff p).comp (normalizedCobCleanWordCoordinates21 k u).toLinearEquiv.toLinearMap

private theorem normalizedCobCleanCoeff_zero_of_read21 (p q : List (CleanBlock21 u))
    {x : NormalizedBlockAlgebra21 k u}
    (hx : normalizedCobCleanWordCoordinates21 k u x = word q) (hp : p ≠ q) :
    normalizedCobCleanCoeff21 u p x = 0 := by
  classical
  change coeff (k:=k) p (normalizedCobCleanWordCoordinates21 k u x) = 0
  rw [hx,coeff_word,if_neg hp]

theorem normalizedCobCleanCoeff_killsSingleton21 (p : List (CleanBlock21 u)) (hp : 2 ≤ p.length) :
    normalizedCobSingletonSpan21 k u ≤ LinearMap.ker (normalizedCobCleanCoeff21 (k:=k) u p) := by
  have hne (q : List (CleanBlock21 u)) (hq : q.length < 2) : p ≠ q := by
    intro h
    have h' := congrArg List.length h
    omega
  have hv (a : Sigma J) :
      normalizedCobCleanCoeff21 u p (projectedCobOneBlock21 (k:=k) u [a]) = 0 := by
    by_cases h : a = u
    · subst a
      rw [projectedCobOneBlock_unit21]
      exact normalizedCobCleanCoeff_zero_of_read21 u p []
        ((map_one (normalizedCobCleanWordCoordinates21 k u)).trans word_nil.symm)
        (hne [] (show (0 : ℕ) < 2 by decide))
    · let b := normalizedCobCleanSingleton21 u a h
      have hb : normalizedCobCleanWordCoordinates21 k u (projectedCobOneBlock21 (k:=k) u [a]) =
          word [b] := by
        rw [projectedCobOneBlock_nonempty21 u [a] (by simp)]
        exact normalizedCobCleanWordCoordinates_block21 u b
      exact normalizedCobCleanCoeff_zero_of_read21 u p [b] hb (hne [b] (show (1 : ℕ) < 2 by decide))
  have hz : (normalizedCobCleanCoeff21 (k:=k) u p).comp (normalizedCobEtaLinear21 k u) = 0 := by
    apply Finsupp.lhom_ext
    intro a r
    change normalizedCobCleanCoeff21 u p (normalizedCobEtaLinear21 k u (Finsupp.single a r)) = 0
    rw [normalizedCobEtaLinear_single21,map_smul,hv,smul_zero]
  intro x hx
  obtain ⟨v,rfl⟩ := hx
  exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hz v)

def normalizedCobPairCutWords21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) : List (CleanBlock21 u) :=
  [normalizedCobCleanSingleton21 u a ha,normalizedCobCleanSingleton21 u b hb]

def normalizedCobFirstSeparatorSelector21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) :
    normalizedCobAfterSingleton21 k u →ₗ[k] k :=
  (normalizedCobSingletonSpan21 k u).liftQ (normalizedCobCleanCoeff21 u
    (normalizedCobPairCutWords21 u a b ha hb)) (normalizedCobCleanCoeff_killsSingleton21 u
      (normalizedCobPairCutWords21 u a b ha hb) (show (2 : ℕ) ≤ 2 from le_rfl))

theorem normalizedCobFirstSeparatorSelector_mk21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u)
    (x : NormalizedBlockAlgebra21 k u) :
    normalizedCobFirstSeparatorSelector21 u a b ha hb (normalizedCobAfterSingletonMk21 k u x) =
      coeff (normalizedCobPairCutWords21 u a b ha hb) (normalizedCobCleanWordCoordinates21 k u x) :=
  rfl

theorem normalizedCobFirstSeparatorSelector_uncut21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) :
    normalizedCobFirstSeparatorSelector21 u a b ha hb (normalizedCobAfterSingletonUncut21 k u a b) = 0 := by
  classical
  have h : normalizedCobPairCutWords21 u a b ha hb ≠ [normalizedCobCleanPair21 u a b ha hb] := by
    intro h
    exact (by decide : (2 : ℕ) ≠ 1) (congrArg List.length h)
  unfold normalizedCobAfterSingletonUncut21
  rw [normalizedCobFirstSeparatorSelector_mk21,normalizedCobPairUncut_coordinates21 u a b ha hb,
    coeff_word,if_neg h]

theorem normalizedCobFirstSeparatorSelector_cut21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) :
    normalizedCobFirstSeparatorSelector21 u a b ha hb (normalizedCobAfterSingletonCut21 k u a b) = 1 := by
  classical
  have h : normalizedCobPairCutWords21 u a b ha hb =
      [normalizedCobCleanSingleton21 u a ha,normalizedCobCleanSingleton21 u b hb] := rfl
  unfold normalizedCobAfterSingletonCut21
  rw [normalizedCobFirstSeparatorSelector_mk21,normalizedCobPairCut_coordinates21 u a b ha hb,
    coeff_word,if_pos h]

#print axioms normalizedCobCleanCoeff_killsSingleton21
#print axioms normalizedCobFirstSeparatorSelector_mk21
#print axioms normalizedCobFirstSeparatorSelector_uncut21
#print axioms normalizedCobFirstSeparatorSelector_cut21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
