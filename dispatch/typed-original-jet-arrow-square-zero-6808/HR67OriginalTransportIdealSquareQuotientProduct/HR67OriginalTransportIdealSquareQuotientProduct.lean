import HigherReconstruction.HR67OriginalTransportIdealSquare
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The representative product read in a quotient by the exact
transported ideal square, while all rings are locally typed. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

private theorem mul_mem_originalTransportIdealSquare {A : Type*} [Ring A]
    (I : Ideal A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    x * y ∈ originalTransportIdealSquare I := by
  change x * y ∈ I ^ Nat.succ 1
  rw [Submodule.pow_succ]
  have hx' : x ∈ I ^ Nat.succ 0 := by
    rw [Submodule.pow_succ, Submodule.pow_zero]
    have h₁ : (1 : A) ∈ (1 : Ideal A) := by simp [Ideal.one_eq_top]
    simpa only [one_mul] using (Ideal.mul_mem_mul h₁ hx)
  exact Ideal.mul_mem_mul hx' hy

theorem idealQuotient_mk_mul_eq_zero_of_originalTransportIdealSquare
    (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
    (I J : Ideal A) [I.IsTwoSided] (h : I = originalTransportIdealSquare J)
    {x y : A} (hx : x ∈ J) (hy : y ∈ J) :
    Ideal.Quotient.mkₐ k I x * Ideal.Quotient.mkₐ k I y = 0 := by
  let j : A →ₐ[k] (A ⧸ I) := Ideal.Quotient.mkₐ k I
  have hxy : x * y ∈ I := by
    rw [h]
    exact mul_mem_originalTransportIdealSquare J hx hy
  have he : Ideal.Quotient.mk I (x * y) = 0 ↔ x * y ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem
  have hj : j (x * y) = 0 := he.mpr hxy
  change j x * j y = 0
  exact (map_mul j x y).symm.trans hj

#print axioms idealQuotient_mk_mul_eq_zero_of_originalTransportIdealSquare
end HigherReconstruction.FiniteQuotient.Recognition
