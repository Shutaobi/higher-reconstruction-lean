import HigherReconstruction.PeifferSlots
import Mathlib.RingTheory.TensorProduct.Basic

/-! 
The generic fibre as an actual tensor product. Denominators t^(3n)
suffice without any freeness of the algebra or any continuity hypothesis.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
open ResidueDual ResidueDual.Parameter
open scoped TensorProduct
universe u
variable {K R S : Type u} [Field K] [Ring R] [Ring S] [Algebra (O K) R] [Algebra (O K) S]

namespace Cube
open PowerSeries

def part (n : ℕ) : R →ₗ[O K] Localized K R :=
  TensorProduct.mk _ _ _ (frac 1 (3*n))

theorem part_lattice (a : R) : part (K:=K) 0 a = lattice (k:=K) a := by
  unfold part lattice
  rw [Nat.mul_zero,frac_of_series,map_one]

theorem part_shift (n m : ℕ) (a : R) :
    part (K:=K) (n+m) ((X:O K)^(3*m) • a) = part (K:=K) n a := by
  change frac 1 (3*(n+m)) ⊗ₜ[O K] ((X:O K)^(3*m) • a) = frac 1 (3*n) ⊗ₜ[O K] a
  rw [← TensorProduct.smul_tmul,frac_mul_series,mul_one,Nat.mul_add,← one_mul (X^(3*m) : O K),
    frac_shift]

theorem denominators (l : L K) : ∃ n : ℕ, ∃ x, frac x (3*n) = l := by
  obtain ⟨n,x,rfl⟩ := frac_repr l
  exact ⟨n,x*X^(2*n), by rw [show 3*n = n + 2*n by omega,frac_shift]⟩

theorem part_tmul (n : ℕ) (x : O K) (a : R) :
    frac x (3*n) ⊗ₜ[O K] a = part (K:=K) n (x • a) := by
  change _ = frac 1 (3*n) ⊗ₜ[O K] (x • a)
  rw [← TensorProduct.smul_tmul,frac_mul_series,mul_one]

theorem part_sum (n m : ℕ) (a b : R) :
    part (K:=K) n a + part (K:=K) m b =
      part (K:=K) (n+m) ((X:O K)^(3*m) • a + (X:O K)^(3*n) • b) := by
  rw [map_add,part_shift,Nat.add_comm n m,part_shift]

theorem part_rep (z : Localized K R) : ∃ n : ℕ, ∃ a, part (K:=K) n a = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,0,map_zero _⟩
  | tmul l a =>
    obtain ⟨n,x,rfl⟩ := denominators l
    exact ⟨n,_,(part_tmul n x a).symm⟩
  | add a b ha hb =>
    obtain ⟨n,x,rfl⟩ := ha
    obtain ⟨m,y,rfl⟩ := hb
    exact ⟨_,_,(part_sum n m x y).symm⟩

theorem part_mul (n m : ℕ) (a b : R) :
    part (K:=K) n a * part (K:=K) m b = part (K:=K) (n+m) (a*b) := by
  have e : denom (k:=K) (3*n) * denom (k:=K) (3*m) = denom (k:=K) (3*(n+m)) :=
    Subtype.ext (by change X^(3*n) * X^(3*m) = (X:O K)^(3*(n+m)); rw [Nat.mul_add,pow_add])
  change (frac 1 (3*n) ⊗ₜ[O K] a)*(frac 1 (3*m) ⊗ₜ[O K] b) =
    frac 1 (3*(n+m)) ⊗ₜ[O K] (a*b)
  rw [Algebra.TensorProduct.tmul_mul_tmul,frac,frac,← IsLocalization.mk'_mul,e,one_mul]
  rfl

end Cube

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
