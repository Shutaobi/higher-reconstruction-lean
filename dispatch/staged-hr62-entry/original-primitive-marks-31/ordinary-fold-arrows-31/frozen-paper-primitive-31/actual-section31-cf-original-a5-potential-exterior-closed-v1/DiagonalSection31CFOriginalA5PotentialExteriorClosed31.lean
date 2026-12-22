import HigherReconstruction.DiagonalSection31CFOriginalA5PotentialDetByColumn31
import HigherReconstruction.DiagonalSection31CFOriginalA5DeletedRowSlot31
import HigherReconstruction.DiagonalSection31CFOriginalA5OrderedSymmetricSlot31

/-! The exact constant-vector exterior derivative formula for the
original local ordered wedge. Deletion means r.succAbove, in the same
orientation as the boundary cofactor. Curvature and boundary
integration are not asserted. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

theorem cf31OriginalA5PotentialExteriorDerivative_zero_of_symm31
    (f : E → Fin m → ℝ) (x : E) (hf : ContDiffAt ℝ 2 f x)
    (hess : ∀ a b : E, fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ (fderiv ℝ f) x b a)
    (v : Fin (m+1) → E) :
    (∑ r : Fin (m+1), (-1 : ℝ)^r.val *
      fderiv ℝ (fun y => (Matrix.of (fun (a j : Fin m) =>
        fderiv ℝ f y (v (r.succAbove a)) j)).det) x (v r)) = 0 := by
  let W (j : Fin m) (a : Fin (m+1)) : ℝ := fderiv ℝ f x (v a) j
  let H (i : Fin m) (r a : Fin (m+1)) : ℝ := fderiv ℝ (fderiv ℝ f) x (v r) (v a) i
  have symm (i : Fin m) (r a : Fin (m+1)) : H i r a = H i a r :=
    congrArg (fun z : Fin m → ℝ => z i) (hess (v r) (v a))
  have read (r : Fin (m+1)) :
      fderiv ℝ (fun y => (Matrix.of (fun (a j : Fin m) =>
        fderiv ℝ f y (v (r.succAbove a)) j)).det) x (v r) =
        ∑ i : Fin m, (Matrix.of (fun (a j : Fin m) =>
          if j=i then H i r (r.succAbove a) else W j (r.succAbove a))).det :=
    cf31OriginalPotentialDet_fderivByColumn31 f x hf (fun a => v (r.succAbove a)) (v r)
  simp_rw [read, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  exact (cf31OriginalA5DeletedRowSlot_reindex31 i (H i) W).trans
    (cf31OriginalA5OrderedSymmetricSlot_cancel31 i (H i) (symm i) W)

#print axioms cf31OriginalA5PotentialExteriorDerivative_zero_of_symm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
