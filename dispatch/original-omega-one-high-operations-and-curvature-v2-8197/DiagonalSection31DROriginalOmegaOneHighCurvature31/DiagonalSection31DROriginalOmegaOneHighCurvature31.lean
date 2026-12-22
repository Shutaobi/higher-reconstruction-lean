import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHighOperations31

/-! The installed Ω₁ curvature on these very operations, for the
source and for the target: only exterior degrees zero and one remain.
This does not impose any polynomial cutoff or a simplex in higher q. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

theorem omegaOne_curv_above31 (x : A.Zero 1) (f : ℕ) (hf : 1 < f) :
    A.curv x f = 0 := by
  have hH : A.horizontal x f = 0 := by
    rw [horizontal, read, A.omegaOne_zero_above31 x f hf, map_zero, map_zero]
  have hV : A.vertical x f = 0 := by
    cases f with
    | zero => rfl
    | succ a =>
      have hg : (1 : ℤ) < (a : ℤ)+1 := by omega
      rw [vertical]
      have h := A.unary.verticalPiece_omegaOne_above31 (-(a : ℤ)) (a : ℤ) hg (x a)
      change A.move _ (A.unary.verticalPart (-(a : ℤ)) 1
          (changeForm (A.unary.G (-(a : ℤ))).G (A.unary.G (-(a : ℤ))).down
            (piece k 1 (a : ℤ)).subtype (x a))) = 0
      rw [h, map_zero]
  have hB (i : Fin (f+1)) : A.term x f i = 0 := by
    have hi := i.isLt
    have hg : (1 : ℤ) < (i.val : ℤ)+((f-i.val : ℕ) : ℤ) := by omega
    rw [term]
    let p := -(i.val : ℤ)
    let q := -((f-i.val : ℕ) : ℤ)
    have h := (A.pair p q).value_omegaOne_above31 q (i.val : ℤ)
      ((f-i.val : ℕ) : ℤ) hg (x i.val) (x (f-i.val))
    rw [h, map_zero]
  rw [curv, hH, hV, Finset.sum_eq_zero (fun i _ => hB i), smul_zero, zero_add, zero_add]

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
