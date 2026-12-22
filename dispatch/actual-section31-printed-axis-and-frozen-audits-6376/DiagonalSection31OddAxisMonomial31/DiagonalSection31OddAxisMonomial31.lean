import HigherReconstruction.DiagonalNormalHom

/-! One original odd axis in the already compiled divided-coordinate
resolution. Scaling its divided generator by j! reads the written
monomial generator, leaving the other axes in the same coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open scoped TensorProduct
variable {k A I : Type} [Field k] [Ring A] [Algebra k A]
  [Fintype I] [DecidableEq I] {n : ℕ}

def manuscriptAxisMonomial31 (i : I) (m : Cell I n) (z : A ⊗[k] A) :
    Space k A I n :=
  (Nat.factorial (m.count (some i)) : k) • unitAt m z

theorem raise_manuscriptAxis31 [CharZero k] (H : Module.End k (A ⊗[k] A))
    (i : I) (m : Cell I n) (z : A ⊗[k] A) :
    raise H i n (manuscriptAxisMonomial31 i m z) =
      (((m.count (some i)+1 : ℕ) : k)⁻¹) •
        manuscriptAxisMonomial31 i (m.add i) (H z) := by
  have h : ((m.count (some i)+1 : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  calc
    _ = (Nat.factorial (m.count (some i)) : k) • unitAt (m.add i) (H z) := by
      rw [manuscriptAxisMonomial31,map_smul,on_raise]
    _ = _ := by
      rw [manuscriptAxisMonomial31,Cell.add_same,Nat.factorial_succ,Nat.cast_mul,
        smul_smul,← mul_assoc,inv_mul_cancel₀ h,one_mul]

#print axioms manuscriptAxisMonomial31
#print axioms raise_manuscriptAxis31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
end
