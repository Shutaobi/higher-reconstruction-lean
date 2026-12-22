import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Cofactor calculation for the actual S₂ moving block. Column order
is (inward ρ, the s ordered inner ground coordinates, outer center);
row order is (moving aerial x,y, those same s ground rows). At s=1
this recovers the printed three-by-three block. This is not yet the
permutation accounting for the full outer ordered configuration. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index

variable {s : ℕ}

def cf31OriginalA5MixedGroundMatrix31 (ρ : ℝ) (u : Fin s → ℝ) :
    Matrix (Fin (s+2)) (Fin (s+2)) ℝ :=
  Matrix.of fun i j => Fin.cases
    (Fin.lastCases 1 (fun _ : Fin (s+1) => 0) j)
    (fun t => Fin.cases
      (Fin.cases 1 (fun _ : Fin (s+1) => 0) j)
      (fun a : Fin s => Fin.cases (u a) (Fin.lastCases 1 (fun d : Fin s =>
        if a = d then ρ else 0)) j) t) i

private theorem cf31MixedGroundMatrix_deleteOuter31 (ρ : ℝ) (u : Fin s → ℝ) :
    (cf31OriginalA5MixedGroundMatrix31 ρ u).submatrix Fin.succ (Fin.last (s+1)).succAbove =
      Matrix.of (fun i j : Fin (s+1) => Fin.cases
        (Fin.cases 1 (fun _ : Fin s => 0) j)
        (fun a : Fin s => Fin.cases (u a) (fun d : Fin s => if a=d then ρ else 0) j) i) := by
  ext i j
  rw [Matrix.submatrix_apply,Fin.succAbove_last]
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun d => ?_) j
    · rfl
    · rfl
  · refine Fin.cases ?_ (fun d => ?_) j
    · rfl
    · have e : d.succ.castSucc = d.castSucc.succ := Fin.ext rfl
      simp only [cf31OriginalA5MixedGroundMatrix31, Matrix.of_apply, Fin.cases_succ, e,
        Fin.lastCases_castSucc]

/-- The unchanged radial row leaves the exact diagonal block, hence
one factor of the positive physical scale for every retained label. -/
theorem cf31OriginalA5MixedGroundMatrix_det31 (ρ : ℝ) (u : Fin s → ℝ) :
    (cf31OriginalA5MixedGroundMatrix31 ρ u).det = (-1 : ℝ)^(s+1) * ρ^s := by
  let M := cf31OriginalA5MixedGroundMatrix31 ρ u
  let A : Matrix (Fin (s+1)) (Fin (s+1)) ℝ :=
    Matrix.of (fun i j : Fin (s+1) => Fin.cases
      (Fin.cases 1 (fun _ : Fin s => 0) j)
      (fun a : Fin s => Fin.cases (u a) (fun d : Fin s => if a=d then ρ else 0) j) i)
  have hA : A.det = ρ^s := by
    rw [Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
    · have hsub : A.submatrix Fin.succ (0 : Fin (s+1)).succAbove =
          Matrix.diagonal (fun _ : Fin s => ρ) := by
        ext i j
        simp only [A,Matrix.submatrix_apply,Fin.succAbove_zero,Matrix.of_apply,
          Fin.cases_succ,Matrix.diagonal_apply]
      have h00 : A 0 0 = 1 := rfl
      rw [h00,hsub,Fin.val_zero,pow_zero,one_mul,one_mul,Matrix.det_diagonal]
      simp
    · intro i _ hi
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
      have h0 : A 0 j.succ = 0 := rfl
      rw [h0,mul_zero,zero_mul]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  change M.det = _
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single (Fin.last (s+1))]
  · have h0 : M 0 (Fin.last (s+1)) = 1 := by
      simp only [M,cf31OriginalA5MixedGroundMatrix31,Matrix.of_apply,Fin.cases_zero,
        Fin.lastCases_last]
    rw [h0,mul_one,cf31MixedGroundMatrix_deleteOuter31]
    exact congrArg (fun r : ℝ => (-1 : ℝ)^(s+1) * r) hA
  · intro i _ hi
    obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    have h0 : M 0 j.castSucc = 0 := by
      simp only [M,cf31OriginalA5MixedGroundMatrix31,Matrix.of_apply,Fin.cases_zero,
        Fin.lastCases_castSucc]
    rw [h0,mul_zero,zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

#print axioms cf31OriginalA5MixedGroundMatrix_det31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index
end
