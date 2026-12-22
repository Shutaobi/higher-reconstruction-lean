import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChartRatioOpen31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleZeroIff31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionChild31

/-! An actual centered finite chart domain for the published
Eq. (6) inequalities. The indices are true triples C ⊂ B ⊂ P
plus the original sibling D ⊂ P. Every local denominator is proved
nonzero from equality-fibre separation in one native parent.
This establishes the original finite strict neighborhood tests,
not a corner chart homeomorphism, Stokes, or global coverage. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

private theorem cf31ARRTWChildCenterIn_constant31
    (P : CF31ARRTWRetainedSubset31 b n) (S : Finset (CFDoubleLabels31 b n))
    (hSP : S ⊆ P.val) (hS : S.Nonempty) (w : CF31ARRTWEllipsoidProduct31 b n) (a : ℝ × ℝ)
    (h : ∀ i : ↥S, (w P).val ⟨i.val,hSP i.property⟩ = a) :
    cf31ARRTWChildCenterIn31 P S hSP w = a := by
  obtain ⟨i,hi⟩ := hS
  letI : Nonempty (↥S) := ⟨⟨i,hi⟩⟩
  have hn : (Fintype.card (↥S) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card (↥S))).ne'
  unfold cf31ARRTWChildCenterIn31
  rw [funext h]
  apply Prod.ext
  · change (∑ _i : ↥S, a.1) / ((Finset.univ : Finset (↥S)).card : ℝ) = a.1
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn
  · change (∑ _i : ↥S, a.2) / ((Finset.univ : Finset (↥S)).card : ℝ) = a.2
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn

theorem cf31ARRTWChartRatio6_siblingCenter_ne31
    (P B : CF31ARRTWRetainedSubset31 b n) (D : Finset (CFDoubleLabels31 b n))
    (hBP : B.val ⊆ P.val) (hDP : D ⊆ P.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (i j : ↥P.val)
    (hB : B.val = cf31ARRTWCollisionChild31 w P i)
    (hD : D = cf31ARRTWCollisionChild31 w P j)
    (hne : (w P).val i ≠ (w P).val j) :
    cf31ARRTWChartRatio6SiblingGap31 P B hBP D hDP w ≠ 0 := by
  have hb : B.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one B.property)
  have hd : D.Nonempty := ⟨j.val,hD.symm ▸ (cf31ARRTWCollisionChild_mem31 w P j j).mpr rfl⟩
  have hbRead : cf31ARRTWChildCenterIn31 P B.val hBP w = (w P).val i :=
    cf31ARRTWChildCenterIn_constant31 P B.val hBP hb w ((w P).val i)
      (fun a => (cf31ARRTWCollisionChild_mem31 w P i ⟨a.val,hBP a.property⟩).mp (hB ▸ a.property))
  have hdRead : cf31ARRTWChildCenterIn31 P D hDP w = (w P).val j :=
    cf31ARRTWChildCenterIn_constant31 P D hDP hd w ((w P).val j)
      (fun a => (cf31ARRTWCollisionChild_mem31 w P j ⟨a.val,hDP a.property⟩).mp (hD ▸ a.property))
  unfold cf31ARRTWChartRatio6SiblingGap31
  rw [hbRead,hdRead]
  exact sub_ne_zero.mpr hne.symm

theorem cf31ARRTWChartRatio6_actualCenterMem31
    (P B : CF31ARRTWRetainedSubset31 b n) (C D : Finset (CFDoubleLabels31 b n))
    (hBP : B.val ⊆ P.val) (hCB : C ⊆ B.val) (hDP : D ⊆ P.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i j : ↥P.val) (hB : B.val = cf31ARRTWCollisionChild31 w P i)
    (hD : D = cf31ARRTWCollisionChild31 w P j)
    (hne : (w P).val i ≠ (w P).val j) (c : ℝ) (hc : 0 < c) :
    cf31ARRTWChartRatio6SiblingGap31 P B hBP D hDP w ≠ 0 ∧
      cf31ARRTWChartRatio6Native31 P B hBP C D hCB hDP w < c := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one B.property)
  let A : ↥B.val := ⟨a,ha⟩
  have ea : (w P).val ⟨a,hBP ha⟩ = (w P).val i :=
    (cf31ARRTWCollisionChild_mem31 w P i ⟨a,hBP ha⟩).mp (hB ▸ ha)
  have eq : cf31ARRTWCollisionChild31 w P ⟨a,hBP ha⟩ = cf31ARRTWCollisionChild31 w P i :=
    cf31ARRTWCollisionChild_congr31 w P ⟨a,hBP ha⟩ i ea
  have incl : B.val ⊆ cf31ARRTWCollisionChild31 w P ⟨A.val,hBP A.property⟩ := by
    intro t ht
    exact (hB.trans eq.symm) ▸ ht
  have hz : cf31ARRTWActualChildScale31 P B hBP w = 0 :=
    (cf31ARRTWActualChildScale_zero_iff31 P B hBP w hw A).mpr incl
  exact ⟨cf31ARRTWChartRatio6_siblingCenter_ne31 P B D hBP hDP w i j hB hD hne,
    cf31ARRTWChartRatio6Native_center31 P B hBP C D hCB hDP w hz c hc⟩

#print axioms cf31ARRTWChartRatio6_siblingCenter_ne31
#print axioms cf31ARRTWChartRatio6_actualCenterMem31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
