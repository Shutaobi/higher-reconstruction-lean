import HigherReconstruction.ContactBarShuffleSplit

/-! Labelled shuffle endpoints with repeated colors. Swapping identical
colors gives a genuine permutation of the remaining word after deletion.
Thus the color multiplicities, not a sign-free heuristic, account for
the difference between ordinary powers and divided powers. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarAdjacent

open Finset
universe u w
variable {A W : Type u} [AddCommGroup W]

def permuteWords {n : ℕ} (x : Fin n → A) (f : (Fin n → A) → W) : W :=
  ∑ σ : Equiv.Perm (Fin n), f (x ∘ σ)

def rightComp {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun σ := σ.trans e
  invFun σ := σ.trans e.symm
  left_inv σ := by ext j; simp
  right_inv σ := by ext j; simp

theorem permuteWords_rename {n : ℕ} (x : Fin n → A)
    (f : (Fin n → A) → W) (e : Equiv.Perm (Fin n)) :
    permuteWords (x ∘ e) f = permuteWords x f := by
  exact Equiv.sum_comp (rightComp e) (fun σ => f (x ∘ σ))

theorem swap_color_fixed {J : Type w} [DecidableEq J] (v : J → A) (p q a : J)
    (h : v p = v q) : v (Equiv.swap p q a) = v a := by
  by_cases hp : a = p
  · subst a
    simpa using h.symm
  by_cases hq : a = q
  · subst a
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hp hq]

theorem deleted_colored_words {n : ℕ} (v : Fin (n+1) → A) (p q : Fin (n+1))
    (h : v p = v q) :
    ∃ e : Equiv.Perm (Fin n), deleteFirst v p = deleteFirst v q ∘ e := by
  let s := ((Equiv.swap 0 p).trans (Equiv.swap p q)).trans (Equiv.swap 0 q)
  have hz : s 0 = 0 := by simp [s]
  -- Make the chosen pair explicit while retaining the whole permutation.
  let pair := Equiv.Perm.decomposeFin s
  let f := pair.2
  have bs : Equiv.Perm.decomposeFin.symm pair = s := Equiv.symm_apply_apply _ _
  have b0 : pair.1 = 0 := by
    have be := congrArg (fun x : Equiv.Perm (Fin (n+1)) => x 0) bs
    exact ((Equiv.Perm.decomposeFin_symm_apply_zero pair.1 pair.2).symm.trans be).trans hz
  refine ⟨f,?_⟩
  funext j
  have be := congrArg (fun x : Equiv.Perm (Fin (n+1)) => x j.succ) bs
  have eq : (f j).succ = s j.succ := by
    calc
      (f j).succ = (Equiv.swap 0 pair.1) (pair.2 j).succ := by simp [b0,f]
      _ = Equiv.Perm.decomposeFin.symm pair j.succ :=
        (Equiv.Perm.decomposeFin_symm_apply_succ pair.2 pair.1 j).symm
      _ = s j.succ := be
  change v (Equiv.swap 0 p j.succ) = v (Equiv.swap 0 q (f j).succ)
  rw [eq]
  change v (Equiv.swap 0 p j.succ) =
    v (Equiv.swap 0 q (Equiv.swap 0 q (Equiv.swap p q (Equiv.swap 0 p j.succ))))
  rw [Equiv.swap_apply_self]
  exact (swap_color_fixed v p q _ h).symm

theorem deleted_shuffle_color_invariant {n : ℕ} (v : Fin (n+1) → A)
    (f : A → (Fin n → A) → W) (p q : Fin (n+1)) (h : v p = v q) :
    permuteWords (deleteFirst v p) (f (v p)) =
      permuteWords (deleteFirst v q) (f (v q)) := by
  obtain ⟨e,he⟩ := deleted_colored_words v p q h
  rw [he,h,permuteWords_rename]

variable {C : Type u} [DecidableEq C]

def countColor {J : Type w} [Fintype J] (v : J → C) (c : C) : ℕ :=
  (univ.filter (fun j => v j = c)).card

def restShuffle {n : ℕ} (v : Fin (n+1) → C)
    (f : C → (Fin n → C) → W) (c : C) : W :=
  if h : ∃ p, v p = c then
    permuteWords (deleteFirst v (Classical.choose h)) (f c)
  else 0

theorem restShuffle_spec {n : ℕ} (v : Fin (n+1) → C)
    (f : C → (Fin n → C) → W) (p : Fin (n+1)) :
    restShuffle v f (v p) = permuteWords (deleteFirst v p) (f (v p)) := by
  have h : ∃ q, v q = v p := ⟨p,rfl⟩
  rw [restShuffle,dif_pos h]
  have he := Classical.choose_spec h
  simpa only [he] using deleted_shuffle_color_invariant v f (Classical.choose h) p he

variable [Fintype C]

theorem multiplicities {n : ℕ} (v : Fin (n+1) → C)
    (f : C → (Fin n → C) → W) :
    (∑ σ : Equiv.Perm (Fin (n+1)), early v f σ) =
      ∑ c : C, countColor v c • restShuffle v f c := by
  rw [sum_early_split]
  change (∑ p : Fin (n+1), permuteWords (deleteFirst v p) (f (v p))) = _
  simp_rw [← restShuffle_spec]
  rw [← sum_fiberwise univ v (fun p => restShuffle v f (v p))]
  apply sum_congr rfl
  intro c _
  rw [countColor, ← sum_const]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

#print axioms deleted_colored_words
#print axioms multiplicities
end HigherReconstruction.ContactFormal.BarAdjacent
