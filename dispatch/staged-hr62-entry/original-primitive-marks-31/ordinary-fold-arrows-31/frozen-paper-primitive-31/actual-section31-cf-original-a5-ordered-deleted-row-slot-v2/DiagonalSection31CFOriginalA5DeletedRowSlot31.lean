import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Exact cofactor reindexing of the A.5 ordered differential. The
deleted tangent is the row selected by the auxiliary first column.
All other tangent positions keep their original deletion order. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31OriginalA5DeletedRowSlot_reindex31 {m : ℕ} (i : Fin m)
    (H : Fin (m+1) → Fin (m+1) → ℝ) (W : Fin m → Fin (m+1) → ℝ) :
    (∑ r : Fin (m+1), (-1 : ℝ)^r.val *
      (Matrix.of (fun (a j : Fin m) =>
        if j=i then H r (r.succAbove a) else W j (r.succAbove a))).det) =
      ∑ σ : Equiv.Perm (Fin (m+1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (H (σ 0) (σ i.succ) *
          ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, W j (σ j.succ)) := by
  let A (r : Fin (m+1)) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
    Matrix.of (fun a => Fin.cons (if a=r then 1 else 0)
      (fun j : Fin m => if j=i then H r a else W j a))
  have hL (r : Fin (m+1)) : (A r).det =
      (-1 : ℝ)^r.val * (Matrix.of (fun (a j : Fin m) =>
        if j=i then H r (r.succAbove a) else W j (r.succAbove a))).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single r]
    · have hM : (A r).submatrix r.succAbove Fin.succ =
          Matrix.of (fun (a j : Fin m) =>
            if j=i then H r (r.succAbove a) else W j (r.succAbove a)) := by
        ext a j
        simp only [A, Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ]
      have h₀ : A r r 0 = 1 := by
        change (if r=r then (1 : ℝ) else 0) = 1
        exact if_pos rfl
      rw [h₀, mul_one, hM]
    · intro a _ har
      have h₀ : A r a 0 = 0 := by
        simp only [A, Matrix.of_apply, Fin.cons_zero, if_neg har]
      rw [h₀, mul_zero, zero_mul]
    · simp
  have hP (r : Fin (m+1)) (σ : Equiv.Perm (Fin (m+1))) :
      (∏ j : Fin (m+1), A r (σ j) j) =
        (if σ 0 = r then (1 : ℝ) else 0) *
          (H r (σ i.succ) *
            ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, W j (σ j.succ)) := by
    have h₀ : A r (σ 0) 0 = (if σ 0 = r then (1 : ℝ) else 0) := by
      simp only [A, Matrix.of_apply, Fin.cons_zero]
    have hs (j : Fin m) : A r (σ j.succ) j.succ =
        (if j=i then H r (σ j.succ) else W j (σ j.succ)) := by
      simp only [A, Matrix.of_apply, Fin.cons_succ]
    rw [Fin.prod_univ_succ, h₀]
    simp_rw [hs]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
      (fun j => if j=i then H r (σ j.succ) else W j (σ j.succ)) (Finset.mem_univ i), if_pos rfl]
    apply congrArg (fun z : ℝ => (if σ 0=r then 1 else 0) * (H r (σ i.succ) * z))
    refine Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)
  calc
    _ = ∑ r : Fin (m+1), (A r).det :=
      Finset.sum_congr rfl (fun r _ => (hL r).symm)
    _ = ∑ r : Fin (m+1), ∑ σ : Equiv.Perm (Fin (m+1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((if σ 0 = r then 1 else 0) *
            (H r (σ i.succ) * ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              W j (σ j.succ))) := by
      simp only [Matrix.det_apply', hP]
    _ = ∑ σ : Equiv.Perm (Fin (m+1)), ∑ r : Fin (m+1),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((if σ 0 = r then 1 else 0) *
            (H r (σ i.succ) * ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i,
              W j (σ j.succ))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Finset.sum_eq_single (σ 0)]
      · rw [if_pos rfl, one_mul]
      · intro r _ hr
        rw [if_neg (Ne.symm hr), zero_mul, mul_zero]
      · simp

#print axioms cf31OriginalA5DeletedRowSlot_reindex31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
