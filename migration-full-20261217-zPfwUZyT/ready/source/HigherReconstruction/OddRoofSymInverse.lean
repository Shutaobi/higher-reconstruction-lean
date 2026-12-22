import HigherReconstruction.OddRoofSymSplit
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


/-- Position convention: σ sends the original labels to their new positions.
In `orientation k X π` the permutation instead sends new slots back to labels. -/
def positions (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then d i * d j else 0

theorem inverse_positions (d : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    inversions d π = positions d π.symm := by
  rw [inversions,← Equiv.sum_comp π.symm (fun i => ∑ j, tick d π i j),
    positions,sum_comm (f:=fun i j => if i < j ∧ π.symm j < π.symm i then d i*d j else 0)]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp π.symm (fun j => tick d π (π.symm i) j)]
  apply sum_congr rfl
  intro j _
  rw [tick,apply_symm_apply,apply_symm_apply,mul_comm (d i) (d j)]
  exact if_congr and_comm rfl rfl

omit [Fintype I] [DecidableEq I] in
theorem positions_koszul (k : Type) [Field k] (X : Fin n → Key I)
    (π : Equiv.Perm (Fin n)) :
    orientation k X π = Weight.χ k (positions (shifts X) π.symm) := by
  rw [orientation,inverse_positions]

/-- Position and slot conventions cannot use the same permutation blindly:
the cycle [1,2,0] switches exactly one pair of odd labels. -/
theorem cycle_check :
    let d : Fin 3 → ℤ := fun i => if i=2 then 0 else 1
    let π : Equiv.Perm (Fin 3) := swap 0 1 * swap 1 2
    inversions d π = 1 ∧ positions d π = 0 := by decide

#print axioms inverse_positions
#print axioms positions_koszul
#print axioms cycle_check
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
