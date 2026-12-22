import HigherReconstruction.DiagonalBRTVLiteralCOSSourceDifferentialSums21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceUnitSiteZero21
import HigherReconstruction.DiagonalBRTVLiteralCOSUnitSiteClassify21
import HigherReconstruction.DiagonalBRTVLiteralCOSUnitSplitClassify21

/-! An insertion or split not on the literal chosen-unit roster has
zero value in the source quotient. The classification uses the index
of the chosen occurrence, not a choice among equal unit letters. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem cosNonzeroInsertion_neighbor21 {m : Ops k (Sigma J)} (st : StrictMinimal (susp J) u m)
    (l r p c s : List (Sigma J)) (h : (p,c,s) ∈ insertionSites (l++[u]++r))
    (hnz : projectedCobInsertionAt21 u m (p,c,s) ≠ 0) :
    (∃ a r', r = a::r' ∧ (p,c,s) = (l,[u,a],r')) ∨
      (∃ l' a, l = l'++[a] ∧ (p,c,s) = (l',[a,u],r)) := by
  have e := cosSelectedUnit_sitePosition21 l r p c s u h
  by_cases hp : l.length < p.length
  · exact (hnz (cosOutsideUnitInsertion_zero21 u m p c s
      (List.mem_append.mpr (Or.inl (e.1 hp))))).elim
  by_cases hs : p.length+c.length ≤ l.length
  · exact (hnz (cosOutsideUnitInsertion_zero21 u m p c s
      (List.mem_append.mpr (Or.inr (e.2.2 hs))))).elim
  have h₀ : p.length ≤ l.length := by omega
  have h₁ : l.length < p.length+c.length := by omega
  by_cases hc : c.length = 2
  · exact cosSelectedUnit_binarySite21 l r p c s u h hc h₀ h₁
  · exact (hnz (by
      change projectedCobOneBlockLinear21 (k:=k) u (insertAt (susp J) m (p,c,s)) = 0
      rw [cosNonBinaryUnitInsertion_zero21 u st p c s (e.2.1 h₀ h₁) hc,map_zero])).elim

private theorem cosLength_one_of_member21 {A : Type*} {x : A} {xs : List A}
    (h : x ∈ xs) (hl : ¬ 2 ≤ xs.length) : xs.length = 1 := by
  have h₀ : xs.length ≠ 0 := by
    intro e
    have q := List.length_eq_zero_iff.mp e
    rw [q] at h
    simp at h
  omega

theorem cosNonzeroSplit_endpoint21 (l r p s : List (Sigma J))
    (h : (p,s) ∈ splits (l++[u]++r))
    (hnz : projectedCobSplitAt21 (k:=k) u (p,s) ≠ 0) :
    (l=[] ∧ (p,s)=([u],r)) ∨ (r=[] ∧ (p,s)=(l,[u])) := by
  have e := cosSelectedUnit_splitPosition21 l r p s u h
  by_cases hp : l.length < p.length
  · have hu := e.1 hp
    by_cases h₂ : 2 ≤ p.length
    · exact (hnz (cosSplitWithUnitLeft_zero21 u p s hu h₂)).elim
    exact Or.inl (cosSelectedUnit_leftSingleton21 l r p s u h hp (cosLength_one_of_member21 hu h₂))
  · have hi : p.length ≤ l.length := by omega
    have hu := e.2 hi
    by_cases h₂ : 2 ≤ s.length
    · exact (hnz (cosSplitWithUnitRight_zero21 u p s hu h₂)).elim
    exact Or.inr (cosSelectedUnit_rightSingleton21 l r p s u h hi (cosLength_one_of_member21 hu h₂))

#print axioms cosNonzeroInsertion_neighbor21
#print axioms cosNonzeroSplit_endpoint21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
