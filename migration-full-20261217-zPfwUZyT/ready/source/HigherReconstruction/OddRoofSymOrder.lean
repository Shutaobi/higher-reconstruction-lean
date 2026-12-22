import HigherReconstruction.OddRoofSymAverage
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


/-- Inversions restricted to odd shifted slots. The full set of wedge
letters is used, including the optional period derivative. -/
def crossing (X : Fin n → Key I) (π : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ π j < π i ∧ (X (π i)).s.card % 2 = 1 ∧ (X (π j)).s.card % 2 = 1

def oddPairs (X : Fin n → Key I) (π : Equiv.Perm (Fin n)) :=
  (univ : Finset (Fin n × Fin n)).filter (fun z => crossing X π z.1 z.2)

omit [Fintype I] [DecidableEq I] in
theorem shift_parity (j : Key I) :
    (deg j-1) % 2 = (if j.s.card % 2 = 1 then (1:ℤ) else 0) % 2 := by
  unfold deg Weight.deg
  split <;> omega

omit [Fintype I] [DecidableEq I] in
theorem tick_odd (X : Fin n → Key I) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    tick (shifts X) π i j % 2 =
      (if crossing X π i j then (1:ℤ) else 0) % 2 := by
  rw [tick]
  by_cases h : i < j ∧ π j < π i
  · rw [if_pos h,shifts,shifts]
    have z := Weight.sign_compose (shift_parity (X (π i))) (shift_parity (X (π j)))
    rw [z]
    simp only [crossing,h.1,h.2,true_and]
    split_ifs <;> omega
  have no : ¬crossing X π i j := fun e => h ⟨e.1,e.2.1⟩
  rw [if_neg h,if_neg no]

omit [Fintype I] [DecidableEq I] in
theorem count_odd (X : Fin n → Key I) (π : Equiv.Perm (Fin n)) :
    inversions (shifts X) π % 2 = ((oddPairs X π).card : ℤ) % 2 := by
  have h : ((oddPairs X π).card : ℤ) =
      ∑ i : Fin n, ∑ j : Fin n, if crossing X π i j then (1:ℤ) else 0 := by
    rw [← Fintype.sum_prod_type' (fun i j => if crossing X π i j then (1:ℤ) else 0)]
    simp only [oddPairs,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [h]
  exact same_parity univ _ _ (fun i => same_parity univ _ _ (tick_odd X π i))

omit [Fintype I] [DecidableEq I] in
theorem orientation_koszul (k : Type) [Field k] (X : Fin n → Key I)
    (π : Equiv.Perm (Fin n)) :
    orientation k X π = (-1 : k)^(oddPairs X π).card := by
  rw [orientation,Weight.sign_congr (k:=k) (count_odd X π)]
  simpa using (Weight.sign_act k (oddPairs X π).card (1:k)).symm

#print axioms shift_parity
#print axioms tick_odd
#print axioms count_odd
#print axioms orientation_koszul
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
