import HigherReconstruction.ContactNormalizedBarUnitSigns

/-! Actual unit degeneracies for arbitrary length homogeneous normalized bar
words, including both endpoints and the empty shortening. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open Finset HigherReconstruction.ContactFormal.OddLaurent
  HigherReconstruction.ContactFormal.BarAdjacent

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

theorem keep_ex {n : ℕ} (i : Fin n) (p : Fin (n+1))
    (hl : p ≠ i.castSucc) (hr : p ≠ i.succ) : ∃ j : Fin n, ∃ h : j ≠ i, (keep i j h).val = p := by
  have hₗ : p.val ≠ i.val := fun h => hl (Fin.ext h)
  have hᵣ : p.val ≠ i.val+1 := fun h => hr (Fin.ext h)
  by_cases h : p.val < i.val
  · let j : Fin n := ⟨p.val, by omega⟩
    refine ⟨j,ne_of_lt h, (keep_cast i j h).trans ?_⟩
    exact Fin.ext rfl
  · let j : Fin n := ⟨p.val-1, by omega⟩
    have hj : i < j := by change i.val < p.val-1; omega
    refine ⟨j,ne_of_gt hj,(keep_succ i j hj).trans ?_⟩
    apply Fin.ext
    change p.val-1+1 = p.val
    omega

theorem untouched_merge {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A)
    (i : Fin n) (p : Fin (n+1)) (hp : v p = 1) (hl : p ≠ i.castSucc) (hr : p ≠ i.succ) :
    signedMerge (k:=k) d v i = 0 := by
  obtain ⟨j,h,e⟩ := keep_ex i p hl hr
  have h₁ : v (keep i j h).val = 1 := e ▸ hp
  rw [signedMerge,trim_untouched i j h v h₁,smul_zero]

theorem delete_contains_unit {n : ℕ} (v : Fin (n+1) → A) (p r : Fin (n+1))
    (h : p ≠ r) (hp : v p = 1) : letterTensor (k:=k) (deleteLetter v r) = 0 := by
  obtain ⟨j,e⟩ := Fin.exists_succAbove_eq h
  exact unit_slot_zero _ j (show v (r.succAbove j) = 1 from e ▸ hp)

theorem left_end_untouched {n : ℕ} (v : Fin (n+1) → A) (p : Fin (n+1))
    (h : p ≠ 0) (hp : v p = 1) : leftEnd (k:=k) v = 0 := by
  rw [leftEnd,delete_contains_unit v p 0 h hp,← outerSlot_apply,map_zero]

theorem right_end_untouched {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A)
    (p : Fin (n+1)) (h : p ≠ Fin.last n) (hp : v p = 1) : rightEnd (k:=k) d v = 0 := by
  rw [rightEnd,delete_contains_unit v p (Fin.last n) h hp,← outerSlot_apply,map_zero,smul_zero]

def boundary {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) : Outer k A n :=
  (∑ i : Fin n, signedMerge d v i) + (leftEnd v - rightEnd d v)

theorem boundary_at_start {n : ℕ} (d : Fin (n+2) → ℤ) (v : Fin (n+2) → A)
    (hv : v 0 = 1) (hd : d 0 = 0) : boundary (k:=k) d v = 0 := by
  have h : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by intro e; have H := congrArg Fin.val e; simp at H
  rw [boundary,right_end_untouched d v 0 h hv,sub_zero,
    sum_eq_single (0 : Fin (n+1))]
  · exact unit_start d v hv hd
  · intro i _ hi
    apply untouched_merge d v i 0 hv
    · intro e
      apply hi (Fin.ext (congrArg Fin.val e).symm)
    · intro e
      have E := congrArg Fin.val e
      change 0 = i.val+1 at E
      omega
  · simp

theorem boundary_at_finish {n : ℕ} (d : Fin (n+2) → ℤ) (v : Fin (n+2) → A)
    (hv : v (Fin.last (n+1)) = 1) (hd : d (Fin.last (n+1)) = 0) :
    boundary (k:=k) d v = 0 := by
  have h : Fin.last (n+1) ≠ (0 : Fin (n+2)) := by
    intro e
    have H := congrArg Fin.val e
    simp at H
  rw [boundary,left_end_untouched v _ h hv,zero_sub,
    sum_eq_single (Fin.last n)]
  · rw [unit_finish d v hv hd,add_neg_cancel]
  · intro i _ hi
    apply untouched_merge d v i (Fin.last (n+1)) hv
    · intro e
      have E := congrArg Fin.val e
      change n+1 = i.val at E
      omega
    · intro e
      apply hi
      have E := congrArg Fin.val e
      change n+1 = i.val+1 at E
      exact Fin.ext (by change i.val = n; omega)
  · simp

theorem boundary_at_middle {n : ℕ} (d : Fin (n+2) → ℤ) (v : Fin (n+2) → A) (i : Fin n)
    (hv : v i.castSucc.succ = 1) (hd : d i.castSucc.succ = 0) :
    boundary (k:=k) d v = 0 := by
  have h₀ : i.castSucc.succ ≠ 0 := by
    intro e
    have E := congrArg Fin.val e
    change i.val+1 = 0 at E
    omega
  have h₁ : i.castSucc.succ ≠ Fin.last (n+1) := by
    intro e
    have E := congrArg Fin.val e
    change i.val+1 = n+1 at E
    omega
  have hs : ({i.castSucc,i.succ} : Finset (Fin (n+1))) ⊆ univ := subset_univ _
  have hc : i.castSucc ≠ i.succ := by
    intro e
    have E := congrArg Fin.val e
    change i.val = i.val+1 at E
    omega
  have hsum : (∑ j : Fin (n+1), signedMerge (k:=k) d v j) =
      ∑ j ∈ ({i.castSucc,i.succ} : Finset (Fin (n+1))), signedMerge (k:=k) d v j := by
    symm
    apply sum_subset hs
    intro j _ hj
    have hleft : j ≠ i.castSucc := fun e => hj (by simp [e])
    have hright : j ≠ i.succ := fun e => hj (by simp [e])
    apply untouched_merge d v j i.castSucc.succ hv
    · intro e
      apply hright
      exact Fin.ext (congrArg Fin.val e).symm
    · intro e
      apply hleft
      have E := congrArg Fin.val e
      change i.val+1 = j.val+1 at E
      exact Fin.ext (by change j.val = i.val; omega)
  rw [boundary,left_end_untouched v _ h₀ hv,right_end_untouched d v _ h₁ hv,
    sub_self,add_zero,hsum,sum_insert (by simpa using hc),sum_singleton]
  exact unit_middle d v i hv hd

theorem boundary_unit {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (p : Fin (n+1))
    (hv : v p = 1) (hd : d p = 0) : boundary (k:=k) d v = 0 := by
  cases n with
  | zero =>
    have e : p = 0 := Fin.ext (by have h := p.isLt; change p.val = 0; omega)
    subst p
    rw [boundary,leftEnd,rightEnd]
    have e : Fin.last 0 = (0 : Fin 1) := rfl
    rw [e,hv]
    simp only [Finset.univ_eq_empty, sum_empty, zero_add, mul_zero,
      parity,zpow_zero,one_smul,sub_self]
  | succ n =>
    by_cases first : p = 0
    · subst p
      exact boundary_at_start d v hv hd
    by_cases last : p = Fin.last (n+1)
    · subst p
      exact boundary_at_finish d v hv hd
    have h₀ : p.val ≠ 0 := fun e => first (Fin.ext e)
    have h₁ : p.val ≠ n+1 := fun e => last (Fin.ext e)
    let i : Fin n := ⟨p.val-1, by omega⟩
    have e : i.castSucc.succ = p := by
      apply Fin.ext
      change p.val-1+1 = p.val
      omega
    exact boundary_at_middle d v i (e.symm ▸ hv) (e.symm ▸ hd)

theorem trim_comp {n : ℕ} (i : Fin n) (v : Fin (n+1) → A)
    (σ : Equiv.Perm (Fin (n+1))) :
    trim (k:=k) i (v ∘ σ) Subtype.val = trim i v (outside i.castSucc i.succ σ) := by
  ext a
  rw [trim_apply,trim_apply]
  rfl

theorem signed_eval {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A)
    (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    signedMerge (k:=k) (d ∘ σ) (v ∘ σ) i =
      term i.castSucc i.succ d v (prefixDegree i d) (trim i v) σ := by
  have e : prefixDegree i (d ∘ σ) Subtype.val =
      prefixDegree i d (outside i.castSucc i.succ σ) := rfl
  rw [signedMerge,← prefix_val,e,trim_comp,term]
  rfl

theorem eval_eq_boundary [CharZero k] {C : Type} [Fintype C] [DecidableEq C]
    {n : ℕ} (d : Fin (n+1) → ℤ) (v : C → A) (color : Fin (n+1) → C)
    (σ : Equiv.Perm (Fin (n+1))) :
    evalBoundary (k:=k) d v color σ = boundary (d ∘ σ) (v ∘ color ∘ σ) := by
  rw [evalBoundary,boundary]
  congr 1
  · apply sum_congr rfl
    intro i _
    exact (signed_eval d (v ∘ color) σ i).symm
  · simp only [leftEnd,rightEnd,deleteLetter,Function.comp_apply,Fin.succAbove_zero,
      Fin.succAbove_last,early,late,leftFace,rightFace]
    rfl

#print axioms untouched_merge
#print axioms boundary_at_start
#print axioms boundary_at_finish
#print axioms boundary_at_middle
#print axioms boundary_unit
#print axioms eval_eq_boundary
end HigherReconstruction.ContactFormal.NormalizedBar
