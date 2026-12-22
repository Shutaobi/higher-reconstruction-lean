import HigherReconstruction.HHBarCharNil
import HigherReconstruction.HHBarCharLowen

/-!
# §2.4: polynomiality and specialization of the exponential

A vector-valued polynomial is a finitely supported family of coefficients.
In particular this does not conflate arbitrary formal series with
polynomials, or use convergence of a scalar power series.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


namespace Polynomial
variable {V : Type*} [AddCommGroup V] [Module k V]

def value (t : k) (P : ℕ →₀ V) : V := ∑ n ∈ P.support, t^n • P n

theorem value_range (t : k) (P : ℕ →₀ V) (N : ℕ) (h : ∀ n, N ≤ n → P n = 0) :
    value t P = ∑ n ∈ Finset.range N, t^n • P n := by
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_range.mpr (lt_of_not_ge fun he => Finsupp.mem_support_iff.mp hn (h n he))
  intro n _ hn
  rw [Finsupp.notMem_support_iff.mp hn,smul_zero]

def jet (N : ℕ) (P : ℕ →₀ V) : Fin N → V := fun i => P i.val

theorem separated {P Q : ℕ →₀ V} (h : ∀ N, jet N P = jet N Q) : P = Q := by
  ext n
  exact congrFun (h (n+1)) ⟨n, Nat.lt_succ_self n⟩

end Polynomial

namespace AlgebraBar
open Omitted
attribute [local instance] allAdd allGroup allModule
set_option maxHeartbeats 550000

variable (B : AlgebraBar k g) [CharZero k] {I : Type*} [Fintype I]
    {μ : B.Total →ₗ[k] B.Total →ₗ[k] B.Total}

/-- Coefficients before assuming the omitted class is cubic. -/
def expCoeff (w : B.cycles 0) (z : B.HH p) (n : ℕ) : B.H p :=
  B.chi p ((n.factorial : k)⁻¹ • (⇑(B.ad w p))^[n] z)

def expAt (r : ℕ) (w : B.cycles 0) (z : B.HH p) (t : k) : B.HH p :=
  ∑ n ∈ Finset.range (r/2+1), (t^n / (n.factorial : k)) • (⇑(B.ad w p))^[n] z

def Expires (r : ℕ) (w : B.cycles 0) : Prop :=
  ∀ (d : ℤ) (z : B.HH d) (n : ℕ), r < n*2 → (⇑(B.ad w d))^[n] z = 0

theorem expires (G : Gerstenhaber μ B.lie B.parity)
    (e : I → B.cycles 0) (he : ∀ i, B.Strict (e i)) (w : B.cycles 0) (hw : B.Strict w)
    (cubic : B.Cubic μ e w) : B.Expires (Fintype.card I) w :=
  fun _ => B.ad_nilpotent G e he w hw cubic

variable {r : ℕ} {w : B.cycles 0}

omit [CharZero k] in
theorem expCoeff_zero (h : B.Expires r w) (z : B.HH p) (n : ℕ)
    (hn : r/2+1 ≤ n) : B.expCoeff w z n = 0 := by
  rw [expCoeff,h p z n (by omega),smul_zero,map_zero]

def exponential (h : B.Expires r w) (z : B.HH p) : ℕ →₀ B.H p :=
  Finsupp.onFinset (Finset.range (r/2+1)) (B.expCoeff w z) (by
    intro n hn
    exact Finset.mem_range.mpr (lt_of_not_ge fun ge => hn (B.expCoeff_zero h z n ge)))

omit [CharZero k] in
theorem exponential_apply (h : B.Expires r w) (z : B.HH p) (n : ℕ) :
    B.exponential h z n = B.expCoeff w z n := rfl

omit [CharZero k] in
theorem specialize (h : B.Expires r w) (z : B.HH p) (t : k) :
    Polynomial.value t (B.exponential h z) = B.chi p (B.expAt r w z t) := by
  rw [Polynomial.value_range t _ (r/2+1) (B.expCoeff_zero h z),expAt,map_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [exponential_apply,expCoeff,div_eq_mul_inv,mul_smul,map_smul,map_smul,map_smul]

#print axioms expires
#print axioms exponential
#print axioms specialize
end AlgebraBar
end HigherReconstruction.Characteristic
