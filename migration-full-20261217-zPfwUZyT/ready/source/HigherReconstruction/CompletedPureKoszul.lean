import HigherReconstruction.KoszulFiniteExtension
import HigherReconstruction.CompletedDiagonalRegularity
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exactness of the pure Koszul contraction by the actual diagonal tuple

First adjoin 1−s, then enumerate the z_i−y_i directions using any finite
enumeration. The exact induction uses the previously proved literal
prefix ideal at every step. Transport back to the actual Option-I
coordinate module, using the functional aDot already in DDelta.
-/

namespace HigherReconstruction.CompletedPureKoszul

open CompletedDiagonalOperators CompletedDiagonalFormal CompletedDiagonalSpecialization
open CompletedDiagonalRegularity ExteriorCoordinates KoszulExteriorCone KoszulFiniteExtension
open KoszulHessian DiagonalRegularCoefficients

noncomputable section

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

def selected {n : ℕ} (e : I ≃ Fin n) (m : ℕ) : Finset I :=
  Finset.univ.filter (fun i ↦ (e i).val < m)

omit [DecidableEq I] in
theorem selected_empty {n : ℕ} (e : I ≃ Fin n) : selected e 0 = ∅ := by
  ext i
  simp [selected]

omit [DecidableEq I] in
theorem selected_all {n : ℕ} (e : I ≃ Fin n) : selected e n = Finset.univ := by
  ext i
  simp [selected]

theorem selected_step {m n : ℕ} (e : I ≃ Fin n) (h : m + 1 ≤ n) :
    selected e (m + 1) = insert (e.symm ⟨m, h⟩) (selected e m) := by
  ext i
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  have hval : i = e.symm ⟨m, h⟩ ↔ (e i).val = m := by
    constructor
    · rintro rfl
      rw [Equiv.apply_symm_apply]
    · intro hi
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext hi
  rw [hval]
  omega

omit [DecidableEq I] in
theorem new_not_selected {m n : ℕ} (e : I ≃ Fin n) (h : m + 1 ≤ n) :
    e.symm ⟨m, h⟩ ∉ selected e m := by
  simp [selected]

omit [Fintype I] [DecidableEq I] in
theorem prefix_empty : prefixIdeal (k := k) (∅ : Finset I) = Ideal.span {aTuple none} := by
  simp [prefixIdeal]

omit [Fintype I] in
theorem prefix_insert (T : Finset I) (i : I) :
    prefixIdeal (k := k) (insert i T) = prefixIdeal T ⊔ Ideal.span {aTuple (some i)} := by
  have hm : aTuple (k := k) (some i) ∈ prefixIdeal (insert i T) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, Finset.mem_insert_self _ _, rfl⟩)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨j, hj, rfl⟩)
    · exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
    · rcases Finset.mem_insert.mp (show j ∈ insert i T from hj) with rfl | hj
      · exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))
  · apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ (rfl | ⟨j, hj, rfl⟩)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, Finset.mem_insert_of_mem hj, rfl⟩)
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)

def weights {m n : ℕ} (e : I ≃ Fin n) (h : m ≤ n) : Fin (m + 1) → S k I :=
  Fin.cases (aTuple none) (fun j : Fin m ↦ aTuple (some (e.symm (j.castLE h))))

omit [Fintype I] [DecidableEq I] in
theorem weights_restrict {m n : ℕ} (e : I ≃ Fin n) (h : m + 1 ≤ n) (j : Fin (m + 1)) :
    weights (k := k) e h j.castSucc = weights e (Nat.le_of_succ_le h) j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rfl
  · have he : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    rw [he]
    rfl

omit [Fintype I] [DecidableEq I] in
theorem weights_last {m n : ℕ} (e : I ≃ Fin n) (h : m + 1 ≤ n) :
    weights (k := k) e h (Fin.last (m + 1)) = aTuple (some (e.symm ⟨m, h⟩)) :=
  rfl

theorem partial_exact {n : ℕ} (e : I ≃ Fin n) (m : ℕ) (h : m ≤ n) :
    ExactIn (dot (weights (k := k) e h)) (prefixIdeal (selected e m)) := by
  induction m with
  | zero =>
    rw [selected_empty, prefix_empty]
    have he : weights (k := k) e h (Fin.last 0) = aTuple none := rfl
    have hbase := exact_fin_step (weights (k := k) e h) (⊥ : Ideal (S k I))
      (exact_zero_rank _) (by
        intro s hs
        rw [he] at hs
        exact (Submodule.mem_bot _).mpr (first_axis_regular s ((Submodule.mem_bot _).mp hs)))
    simpa only [bot_sup_eq, he] using hbase
  | succ m ih =>
    have hr : ∀ s, weights (k := k) e h (Fin.last (m + 1)) * s ∈ prefixIdeal (selected e m) →
        s ∈ prefixIdeal (selected e m) := by
      intro s hs
      rw [weights_last] at hs
      exact next_axis_regular (selected e m) (e.symm ⟨m, h⟩) (new_not_selected e h) s hs
    have hw : (fun i : Fin (m + 1) ↦ weights (k := k) e h i.castSucc) =
        weights e (Nat.le_of_succ_le h) := funext (weights_restrict e h)
    have hh := exact_fin_step (weights (k := k) e h) (prefixIdeal (selected e m))
      (by rw [hw]; exact ih (Nat.le_of_succ_le h)) hr
    rw [selected_step e h, prefix_insert]
    simpa only [weights_last] using hh

omit [DecidableEq I] in
theorem dot_aTuple :
    dot (aTuple (k := k) (I := I)) = (aDot : D k I) := by
  apply LinearMap.ext
  intro x
  simp only [dot_apply, aDot, row_apply]

/-- The actual augmented pure diagonal Koszul complex has no
extra cycle class. This does not include u·g_i or the dg-Yoneda step. -/
theorem actual_pure_exact :
    ExactIn (aDot (k := k) (I := I)) diagonalIdeal := by
  let e := Fintype.equivFin I
  let n := Fintype.card I
  let p : Fin (n + 1) ≃ Option I := (finSuccEquiv n).trans (Equiv.optionCongr e.symm)
  have hw : weights (k := k) e (le_refl n) = fun i ↦ aTuple (p i) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · simp [weights, p]
      rfl
  have h0 := partial_exact (k := k) e n (le_refl n)
  rw [hw, selected_all, prefixIdeal_univ] at h0
  have h1 := exact_congr (piCongr (S k I) p) _ _ h0
  rw [dot_congr, dot_aTuple] at h1
  exact h1

#print axioms weights_restrict
#print axioms partial_exact
#print axioms actual_pure_exact

end

end HigherReconstruction.CompletedPureKoszul

