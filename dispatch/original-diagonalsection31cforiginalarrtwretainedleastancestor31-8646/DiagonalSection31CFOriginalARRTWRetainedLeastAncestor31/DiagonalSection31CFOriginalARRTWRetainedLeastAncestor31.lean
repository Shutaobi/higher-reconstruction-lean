import HigherReconstruction.DiagonalSection31CFOriginalARRTWAllSubsetEllipsoid31
import Mathlib.Data.Nat.Find

/-! For the actual finite doubled labels, choose the least nested
cluster containing an entire retained subset. The inputs are the
published nested family with the full set adjoined, and its disjoint
proper children covering that cluster. A retained subset must meet at
least two children there. Use the actual leaf subsets throughout. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTW_originalRetainedLeastAncestor31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (laminar : ∀ B ∈ F, ∀ C ∈ F, B ⊆ C ∨ C ⊆ B ∨ Disjoint B C)
    (S : CF31ARRTWRetainedSubset31 b n) :
    ∃ B : Finset (CFDoubleLabels31 b n), B ∈ F ∧ S.val ⊆ B ∧
      ∀ C ∈ F, S.val ⊆ C → B ⊆ C := by
  classical
  have ex : ∃ m : ℕ, ∃ B : Finset (CFDoubleLabels31 b n),
      B ∈ F ∧ S.val ⊆ B ∧ B.card = m :=
    ⟨Finset.univ.card,Finset.univ,root,Finset.subset_univ _,rfl⟩
  obtain ⟨B,hBF,hSB,hm⟩ := Nat.find_spec ex
  have hS : S.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
  refine ⟨B,hBF,hSB,?_⟩
  intro C hCF hSC
  rcases laminar B hBF C hCF with e | e | e
  · exact e
  · have h : B.card ≤ C.card := hm.le.trans (Nat.find_min' ex ⟨C,hCF,hSC,rfl⟩)
    have eq : B = C := (Finset.eq_of_subset_of_card_le e h).symm
    intro x hx
    rw [← eq]
    exact hx
  · obtain ⟨x,hx⟩ := hS
    exact False.elim ((Finset.disjoint_left.mp e) (hSB hx) (hSC hx))

/-- The children here are the disjoint actual leaf subsets in the
published chart (including singleton leaves). Every nonsingleton
child is a smaller member of the same nested family. -/
theorem cf31ARRTW_originalLeastAncestor_children31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (S : CF31ARRTWRetainedSubset31 b n)
    (B : Finset (CFDoubleLabels31 b n)) (hSB : S.val ⊆ B)
    (least : ∀ C ∈ F, S.val ⊆ C → B ⊆ C)
    (Ch : Finset (Finset (CFDoubleLabels31 b n)))
    (cover : ∀ i ∈ B, ∃ C ∈ Ch, i ∈ C)
    (proper : ∀ C ∈ Ch, ¬ B ⊆ C)
    (child : ∀ C ∈ Ch, 1 < C.card → C ∈ F)
    (position : Finset (CFDoubleLabels31 b n) → ℝ × ℝ)
    (separated : ∀ C ∈ Ch, ∀ D ∈ Ch, C ≠ D → position C ≠ position D)
    (z : CFDoubleLabels31 b n → ℝ × ℝ)
    (center : ∀ C ∈ Ch, ∀ i ∈ C, z i = position C) :
    ∃ (i j : ↥S.val) (C D : Finset (CFDoubleLabels31 b n)),
      C ∈ Ch ∧ D ∈ Ch ∧ i.val ∈ C ∧ j.val ∈ D ∧ C ≠ D ∧ z i.val ≠ z j.val := by
  classical
  have hS : S.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
  obtain ⟨i,hi⟩ := hS
  obtain ⟨C,hCh,hC⟩ := cover i (hSB hi)
  have hnot : ¬ S.val ⊆ C := by
    intro sub
    have hn : 1 < C.card := S.property.trans_le (Finset.card_le_card sub)
    exact proper C hCh (least C (child C hCh hn) sub)
  have hj : ∃ j ∈ S.val, j ∉ C := by
    by_contra H
    apply hnot
    intro j hj
    by_contra h
    exact H ⟨j,hj,h⟩
  obtain ⟨j,hj,hjC⟩ := hj
  obtain ⟨D,hDh,hD⟩ := cover j (hSB hj)
  have e : C ≠ D := by
    intro h
    exact hjC (h.symm ▸ hD)
  refine ⟨⟨i,hi⟩,⟨j,hj⟩,C,D,hCh,hDh,hC,hD,e,?_⟩
  rw [center C hCh i hC,center D hDh j hD]
  exact separated C hCh D hDh e

#print axioms cf31ARRTW_originalRetainedLeastAncestor31
#print axioms cf31ARRTW_originalLeastAncestor_children31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
