import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHighRows31

/-! Only the two genuine exterior rows of the original installed Ω₁
curvature can be nonzero. No polynomial-degree truncation is imposed. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

theorem omegaOne_curv_above31 (x : A.Zero 1) (f : ℕ) (hf : 1 < f) :
    A.curv x f = 0 := by
  have hH : A.horizontal x f = 0 := A.omegaOne_horizontal_above31 x f hf
  have hV : A.vertical x f = 0 := A.omegaOne_vertical_above31 x f hf
  have hB : (∑ i : Fin (f+1), A.term x f i) = 0 :=
    Finset.sum_eq_zero fun i _ => A.omegaOne_term_above31 x f hf i
  rw [curv, hH, hV, hB, smul_zero, zero_add, zero_add]

theorem omegaOne_mc_iff_rows31 (x : A.Zero 1) :
    A.MC x ↔ A.curv x 0 = 0 ∧ A.curv x 1 = 0 := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · intro h f
    match f with
    | 0 => exact h.1
    | 1 => exact h.2
    | a+2 => exact A.omegaOne_curv_above31 x (a+2) (by omega)

#print axioms omegaOne_curv_above31
#print axioms omegaOne_mc_iff_rows31
end HigherReconstruction.HRForms.Ops
end
