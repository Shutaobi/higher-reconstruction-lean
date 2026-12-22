import HigherReconstruction.OddRoofSpinSlots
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


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

/-- Permute the b old letters, then place the distinguished new letter at j. -/
def seating (x : Fin (1+b) × Equiv.Perm (Fin b)) : Equiv.Perm (Fin (1+b)) :=
  join 1 x.2 * (spin 1 x.1)⁻¹

theorem seated (x : Fin (1+b) × Equiv.Perm (Fin b)) :
    seating x x.1 = Fin.castAdd b 0 := by
  have e := (spin 1 x.1).symm_apply_eq.mpr (spin_zero x.1).symm
  change join 1 x.2 ((spin 1 x.1).symm x.1) = _
  rw [e,front]
  rfl

theorem seating_inj (b : ℕ) : Function.Injective (seating (b:=b)) := by
  intro x y h
  have e : x.1 = y.1 := (seating x).injective
    ((seated x).trans (by rw [h,seated]))
  apply Prod.ext e
  rw [seating,seating,e] at h
  exact (join_injective (mul_right_cancel h)).2

def positions (b : ℕ) : (Fin (1+b) × Equiv.Perm (Fin b)) ≃ Equiv.Perm (Fin (1+b)) :=
  Equiv.ofBijective seating ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨seating_inj b, by
      rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,
        Fintype.card_fin,Nat.add_comm 1,Nat.factorial_succ]⟩)

theorem positions_sum {B : Type} [AddCommMonoid B] (f : Equiv.Perm (Fin (1+b)) → B) :
    (∑ τ, f τ) =
      ∑ j : Fin (1+b), ∑ σ : Equiv.Perm (Fin b), f (join 1 σ * (spin 1 j)⁻¹) := by
  rw [← Equiv.sum_comp (positions b) f,Fintype.sum_prod_type]
  rfl

#print axioms seated
#print axioms seating_inj
#print axioms positions
#print axioms positions_sum
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
