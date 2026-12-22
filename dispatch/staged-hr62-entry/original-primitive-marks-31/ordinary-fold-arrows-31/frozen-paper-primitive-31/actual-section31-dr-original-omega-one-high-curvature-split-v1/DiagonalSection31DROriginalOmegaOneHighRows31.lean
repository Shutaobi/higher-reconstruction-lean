import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHighOperations31

/-! The three individual curvature contributions above dimension one.
The original degree transport is applied *after* the zero calculation
on the very same source family and binary pair. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

theorem omegaOne_horizontal_above31 (x : A.Zero 1) (f : ℕ) (hf : 1 < f) :
    A.horizontal x f = 0 := by
  rw [horizontal, read, A.omegaOne_zero_above31 x f hf, map_zero, map_zero]

theorem omegaOne_vertical_above31 (x : A.Zero 1) (f : ℕ) (hf : 1 < f) :
    A.vertical x f = 0 := by
  cases f with
  | zero => rfl
  | succ a =>
    let p : ℤ := -(a : ℤ)
    let e : p+1 = -((a+1 : ℕ) : ℤ)+1+1 := by dsimp only [p]; omega
    have hg : (1 : ℤ) < (a : ℤ)+1 := by omega
    have hv : A.unary.verticalPart p 1 (A.read x a) = 0 :=
      A.unary.verticalPiece_omegaOne_above31 p (a : ℤ) hg (x a)
    calc
      A.vertical x (a+1) = A.move e (A.unary.verticalPart p 1 (A.read x a)) := rfl
      _ = A.move e 0 := congrArg (A.move e) hv
      _ = 0 := map_zero _

theorem omegaOne_term_above31 (x : A.Zero 1) (f : ℕ) (hf : 1 < f)
    (i : Fin (f+1)) : A.term x f i = 0 := by
  have hi := i.isLt
  have hg : (1 : ℤ) < (i.val : ℤ)+((f-i.val : ℕ) : ℤ) := by omega
  rw [term]
  let p := -(i.val : ℤ)
  let q := -((f-i.val : ℕ) : ℤ)
  have h := (A.pair p q).value_omegaOne_above31 q (i.val : ℤ)
    ((f-i.val : ℕ) : ℤ) hg (x i.val) (x (f-i.val))
  rw [h, map_zero]

#print axioms omegaOne_horizontal_above31
#print axioms omegaOne_vertical_above31
#print axioms omegaOne_term_above31
end HigherReconstruction.HRForms.Ops
end
