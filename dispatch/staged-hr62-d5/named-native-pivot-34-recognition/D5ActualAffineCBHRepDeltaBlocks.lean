import D5ActualAffineCBHRepDeltaRawSupport

/-! Exact block support in the same certified δ projectors. Closure
under products and linear combinations will reduce all unsupported
moment entries to zero before taking a quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
universe u
variable {R : Type u} [CommRing R]

def Block (v w : Option V) (M : Mat R) : Prop :=
  E R v * M = M ∧ M * E R w = M

theorem block_E (v : Option V) : Block v v (E R v) := by
  have h : E R v * E R v = E R v := (DeltaMatrices.ortho R v v).trans (if_pos rfl)
  exact ⟨h, h⟩

theorem block_mul {v w z : Option V} {M N : Mat R} (hM : Block v w M) (hN : Block w z N) :
    Block v z (M * N) := by
  exact ⟨by rw [← mul_assoc, hM.1], by rw [mul_assoc, hN.2]⟩

theorem block_add {v w : Option V} {M N : Mat R} (hM : Block v w M) (hN : Block v w N) :
    Block v w (M + N) := by
  exact ⟨by rw [mul_add, hM.1, hN.1], by rw [add_mul, hM.2, hN.2]⟩

theorem block_sub {v w : Option V} {M N : Mat R} (hM : Block v w M) (hN : Block v w N) :
    Block v w (M - N) := by
  exact ⟨by rw [mul_sub, hM.1, hN.1], by rw [sub_mul, hM.2, hN.2]⟩

theorem block_neg {v w : Option V} {M : Mat R} (h : Block v w M) : Block v w (-M) := by
  exact ⟨by rw [mul_neg, h.1], by rw [neg_mul, h.2]⟩

theorem block_smul {v w : Option V} {M : Mat R} (r : R) (h : Block v w M) :
    Block v w (r • M) := by
  exact ⟨by rw [Algebra.mul_smul_comm, h.1], by rw [Algebra.smul_mul_assoc, h.2]⟩

theorem block_entry_zero_left {v w : Option V} {M : Mat R} (hM : Block v w M) (i j : Fin 8)
    (hi : rowVertex i ≠ v) : M i j = 0 := by
  have h : (E R v * M : Mat R) i j = M i j := congrArg (fun N : Mat R => N i j) hM.1
  rw [E_eq_blockDiagonal, Matrix.diagonal_mul, if_neg hi, zero_mul] at h
  exact h.symm

theorem block_entry_zero_right {v w : Option V} {M : Mat R} (hM : Block v w M) (i j : Fin 8)
    (hj : rowVertex j ≠ w) : M i j = 0 := by
  have h : (M * E R w : Mat R) i j = M i j := congrArg (fun N : Mat R => N i j) hM.2
  rw [E_eq_blockDiagonal, Matrix.mul_diagonal, if_neg hj, mul_zero] at h
  exact h.symm

#print axioms block_mul
#print axioms block_smul
#print axioms block_entry_zero_left
#print axioms block_entry_zero_right
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
