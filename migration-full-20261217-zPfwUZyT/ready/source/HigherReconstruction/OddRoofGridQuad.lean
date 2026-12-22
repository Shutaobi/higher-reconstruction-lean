import HigherReconstruction.OddRoofGridFirst
/-! Finite quadrature on ordered monomial tables. The operator is
linear in the table of values and reads only keys with nonzero
coefficient in every input slot. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

variable {V : Type} [AddCommMonoid V] [Module k V]
variable (s₀ : Finset (Key I)) (x : LP k I)

def sweep : ℕ → (List (Key I) → V) → V
  | 0,F => F []
  | n+1,F => ∑ j ∈ s₀, Weight.entry j x • sweep n (fun js => F (j::js))

omit [Fintype I] [DecidableEq I] in
theorem sweep_add (n : ℕ) (F G : List (Key I) → V) :
    sweep s₀ x n (F+G) = sweep s₀ x n F + sweep s₀ x n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    rw [sweep,sweep,sweep,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← smul_add,← ih]
    rfl

omit [Fintype I] [DecidableEq I] in
theorem sweep_smul (n : ℕ) (c : k) (F : List (Key I) → V) :
    sweep s₀ x n (c • F) = c • sweep s₀ x n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [sweep,sweep,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_comm c,← ih]
    rfl

def quad (n : ℕ) : (List (Key I) → V) →ₗ[k] V where
  toFun := sweep s₀ x n
  map_add' := sweep_add s₀ x n
  map_smul' := sweep_smul s₀ x n

omit [Fintype I] [DecidableEq I] in
theorem quad_cons (n : ℕ) (F : List (Key I) → V) :
    quad s₀ x (n+1) F =
      ∑ j ∈ s₀, Weight.entry j x • quad s₀ x n (fun js => F (j::js)) := rfl

omit [Fintype I] [DecidableEq I] in
theorem quad_congr (n : ℕ) {F G : List (Key I) → V}
    (h : ∀ js : List (Key I), js.length = n → (∀ j ∈ js, j ∈ s₀ ∧ Weight.entry j x ≠ 0) →
      F js = G js) :
    quad s₀ x n F = quad s₀ x n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl (by simp)
  | succ n ih =>
    rw [quad_cons,quad_cons]
    apply sum_congr rfl
    intro i hi
    by_cases t : Weight.entry i x = 0
    · rw [t,zero_smul,zero_smul]
    apply congrArg (Weight.entry i x • ·)
    apply ih
    intro js hj hjs
    apply h (i::js) (by simp [hj])
    simpa only [List.forall_mem_cons] using And.intro (And.intro hi t) hjs

#print axioms sweep_add
#print axioms sweep_smul
#print axioms quad_cons
#print axioms quad_congr
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
