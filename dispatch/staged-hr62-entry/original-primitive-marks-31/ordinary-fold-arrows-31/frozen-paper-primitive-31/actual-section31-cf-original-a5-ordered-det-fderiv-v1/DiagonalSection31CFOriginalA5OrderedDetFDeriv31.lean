import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The ordered determinant used in the real CF A.5 form. Differentiate
with the same row/column order as the literal old matrix, and keep the
signed permutation and the one removed column visible. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

theorem cf31OriginalOrderedDet_fderivApply31
    (M : E → Matrix (Fin m) (Fin m) ℝ) (x : E)
    (L : Fin m → Fin m → E →L[ℝ] ℝ)
    (h : ∀ i j, HasFDerivAt (fun y => M y i j) (L i j) x) (v : E) :
    fderiv ℝ (fun y => (M y).det) x v =
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin m, (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, M x (σ j) j) *
          L (σ i) i v := by
  let D (σ : Equiv.Perm (Fin m)) : E →L[ℝ] ℝ :=
    ∑ i : Fin m, (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, M x (σ j) j) •
      L (σ i) i
  let ε (σ : Equiv.Perm (Fin m)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hp (σ : Equiv.Perm (Fin m)) :
      HasFDerivAt (fun y => ∏ i : Fin m, M y (σ i) i) (D σ) x := by
    simpa only [D, Finset.prod_apply] using
      (HasFDerivAt.finset_prod (u := (Finset.univ : Finset (Fin m)))
        (g := fun i y => M y (σ i) i) (g' := fun i => L (σ i) i)
        (fun i _ => h (σ i) i))
  have hp' (σ : Equiv.Perm (Fin m)) :
      HasFDerivAt (fun y => ε σ * ∏ i : Fin m, M y (σ i) i) (ε σ • D σ) x := by
    simpa only [smul_eq_mul] using (hp σ).fun_const_smul (ε σ)
  have hs : HasFDerivAt (fun y => ∑ σ : Equiv.Perm (Fin m), ε σ *
      ∏ i : Fin m, M y (σ i) i) (∑ σ : Equiv.Perm (Fin m), ε σ • D σ) x :=
    HasFDerivAt.fun_sum (fun σ _ => hp' σ)
  have hd : (fun y => (M y).det) =
      (fun y => ∑ σ : Equiv.Perm (Fin m), ε σ * ∏ i : Fin m, M y (σ i) i) :=
    funext (fun y => Matrix.det_apply' (M y))
  rw [hd, hs.fderiv]
  simp only [D, ε, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

#print axioms cf31OriginalOrderedDet_fderivApply31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
