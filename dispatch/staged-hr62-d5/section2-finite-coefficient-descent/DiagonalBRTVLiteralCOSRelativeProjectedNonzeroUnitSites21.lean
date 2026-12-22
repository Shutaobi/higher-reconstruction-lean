import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedHighSiteZero21
import HigherReconstruction.DiagonalBRTVLiteralCOSUnitSiteClassify21
import HigherReconstruction.DiagonalBRTVLiteralCOSUnitSplitClassify21

/-! Which actual sites can survive projection at a chosen occurrence
of one of the relative units. Equal unit letters elsewhere do not
change the original position or the surviving ordered sites. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedNonzeroInsertion_neighbor21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) (i : Slot.{0})
    (l r p c s : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : (p,c,s) ∈ insertionSites (l++[relativeRawUnitLetter21 S i]++r))
    (hnz : relativeProjectedInsertionAt21 S K m (p,c,s) ≠ 0) :
    (∃ a r', r = a::r' ∧ (p,c,s) = (l,[relativeRawUnitLetter21 S i,a],r')) ∨
      (∃ l' a, l = l'++[a] ∧ (p,c,s) = (l',[a,relativeRawUnitLetter21 S i],r)) := by
  have e := cosSelectedUnit_sitePosition21 l r p c s _ h
  by_cases hp : l.length < p.length
  · exact (hnz (relativeProjectedOutsideUnitInsertion_zero21 S K m i p c s
      (List.mem_append.mpr (Or.inl (e.1 hp))))).elim
  by_cases hs : p.length+c.length ≤ l.length
  · exact (hnz (relativeProjectedOutsideUnitInsertion_zero21 S K m i p c s
      (List.mem_append.mpr (Or.inr (e.2.2 hs))))).elim
  have h₀ : p.length ≤ l.length := by omega
  have h₁ : l.length < p.length+c.length := by omega
  by_cases hc : c.length = 2
  · exact cosSelectedUnit_binarySite21 l r p c s _ h hc h₀ h₁
  · exact (hnz (relativeProjectedNonBinaryUnitInsertion_zero21 S K st i p c s
      (e.2.1 h₀ h₁) hc)).elim

private theorem relativeUnitLength_one21 {A : Type*} {u : A} {w : List A}
    (h : u ∈ w) (hn : ¬ 2 ≤ w.length) : w.length = 1 := by
  have h₀ : w.length ≠ 0 := by
    intro e
    rw [List.length_eq_zero_iff.mp e] at h
    simp at h
  omega

theorem relativeProjectedNonzeroSplit_endpoint21 (i : Slot.{0})
    (l r p s : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : (p,s) ∈ splits (l++[relativeRawUnitLetter21 S i]++r))
    (hnz : relativeProjectedSplitAt21 S K (p,s) ≠ 0) :
    (l=[] ∧ (p,s)=([relativeRawUnitLetter21 S i],r)) ∨
      (r=[] ∧ (p,s)=(l,[relativeRawUnitLetter21 S i])) := by
  have e := cosSelectedUnit_splitPosition21 l r p s _ h
  by_cases hp : l.length < p.length
  · have hu := e.1 hp
    by_cases h₂ : 2 ≤ p.length
    · exact (hnz (relativeProjectedSplitHighLeft_zero21 S K i p s hu h₂)).elim
    exact Or.inl (cosSelectedUnit_leftSingleton21 l r p s _ h hp (relativeUnitLength_one21 hu h₂))
  · have hi : p.length ≤ l.length := by omega
    have hu := e.2 hi
    by_cases h₂ : 2 ≤ s.length
    · exact (hnz (relativeProjectedSplitHighRight_zero21 S K i p s hu h₂)).elim
    exact Or.inr (cosSelectedUnit_rightSingleton21 l r p s _ h hi (relativeUnitLength_one21 hu h₂))

#print axioms relativeProjectedNonzeroInsertion_neighbor21
#print axioms relativeProjectedNonzeroSplit_endpoint21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
