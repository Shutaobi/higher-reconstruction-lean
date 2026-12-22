import HigherReconstruction.OddRoofSymInverse
import HigherReconstruction.OddRoofSymReduce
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

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


theorem inversions_id (d : Fin n → ℤ) : inversions d 1 = 0 := by
  have e (i j : Fin n) : tick d 1 i j = 0 := by
    simp [tick,show ¬ (i < j ∧ j < i) from by omega]
  simp only [inversions,e,sum_const_zero]

theorem sign_cocycle (k : Type) [Field k] (d : Fin n → ℤ) (π σ : Equiv.Perm (Fin n)) :
    Weight.χ k (inversions d (π*σ)) =
      Weight.χ k (inversions d π) * Weight.χ k (inversions (d ∘ π) σ) := by
  revert d
  induction π using adjacent_induction with
  | base =>
    intro d
    rw [one_mul,inversions_id,show Weight.χ k 0 = 1 by simp [Weight.χ],one_mul]
    rfl
  | step π u v e ih =>
    intro d
    have eq : (d ∘ swap u v) ∘ (swap u v * π) = d ∘ π := by
      funext i
      simp
    rw [total_swap k d (π*σ) u v e,total_swap k d π u v e,
      ← mul_assoc (swap u v) π σ, ih (d ∘ swap u v),eq,mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem orientation_mul (k : Type) [Field k] (X : Fin n → Key I) (π σ : Equiv.Perm (Fin n)) :
    orientation k X (π*σ) = orientation k X π * orientation k (X ∘ π) σ :=
  sign_cocycle k (shifts X) π σ

omit [Fintype I] [DecidableEq I] in
theorem orientation_inverse (k : Type) [Field k] (X : Fin n → Key I) (π : Equiv.Perm (Fin n)) :
    orientation k (X ∘ π) π⁻¹ = orientation k X π := by
  have e := orientation_mul k X π π⁻¹
  rw [mul_inv_cancel,orient_id] at e
  have t := congrArg (orientation k X π * ·) e
  dsimp only at t
  rw [mul_one,← mul_assoc,show orientation k X π * orientation k X π = 1 from
    Weight.sign_square _,one_mul] at t
  exact t.symm

#print axioms inversions_id
#print axioms sign_cocycle
#print axioms orientation_mul
#print axioms orientation_inverse
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
