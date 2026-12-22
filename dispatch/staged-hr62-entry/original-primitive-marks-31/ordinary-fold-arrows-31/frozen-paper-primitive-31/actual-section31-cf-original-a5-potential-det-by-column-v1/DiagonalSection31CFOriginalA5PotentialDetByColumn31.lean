import HigherReconstruction.DiagonalSection31CFOriginalA5PotentialDetFDeriv31

/-! Regroup the genuine derivative of the original ordered determinant
by the differentiated arc, without reordering the input tangent rows. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

theorem cf31OriginalPotentialDet_fderivByColumn31
    (f : E → Fin m → ℝ) (x : E) (hf : ContDiffAt ℝ 2 f x)
    (v : Fin m → E) (w : E) :
    fderiv ℝ (fun y => (Matrix.of (fun (a j : Fin m) =>
      fderiv ℝ f y (v a) j)).det) x w =
      ∑ i : Fin m, (Matrix.of (fun (a j : Fin m) =>
        if j=i then fderiv ℝ (fderiv ℝ f) x w (v a) i
        else fderiv ℝ f x (v a) j)).det := by
  rw [cf31OriginalPotentialDet_fderivApply31 f x hf v w]
  simp_rw [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun σ _ => ?_))
  apply congrArg (fun t : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * t)
  let p (j : Fin m) : ℝ := if j=i then fderiv ℝ (fderiv ℝ f) x w (v (σ j)) i
    else fderiv ℝ f x (v (σ j)) j
  change (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, fderiv ℝ f x (v (σ j)) j) *
    fderiv ℝ (fderiv ℝ f) x w (v (σ i)) i = ∏ j : Fin m, p j
  have e : (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, fderiv ℝ f x (v (σ j)) j) =
      ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, p j := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    exact (if_neg (Finset.mem_erase.mp hj).1).symm
  have m₀ : fderiv ℝ (fderiv ℝ f) x w (v (σ i)) i = p i := (if_pos rfl).symm
  rw [e, m₀]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

#print axioms cf31OriginalPotentialDet_fderivByColumn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
