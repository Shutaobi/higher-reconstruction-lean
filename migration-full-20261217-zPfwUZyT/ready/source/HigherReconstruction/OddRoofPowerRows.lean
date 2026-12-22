import HigherReconstruction.OddRoofPowerAction
import HigherReconstruction.OddRoofSymPolynomial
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


def rowMap (R : Table P) (n : ℕ) : Space k (Key I) n →ₗ[k] Arrays P :=
  extend k fun X : Fin n → Key I => R (List.ofFn X)

theorem row_eval (R : Table P) (X : Fin n → Key I) :
    rowMap R n (basisWord k X) = R (List.ofFn X) := by
  rw [rowMap,extend_word]

omit [Fintype I] [DecidableEq I] in
theorem orbit_word (k : Type) [Field k] (X : Fin n → Key I) :
    Action.orbit (signed k I n) (basisWord k X) =
      ∑ π : Equiv.Perm (Fin n), orientation k X π • basisWord k (X ∘ π) := by
  rw [Action.orbit_apply]
  simp only [act_word]

theorem averaged (R : Table P) (n : ℕ) :
    rowMap (average R) n =
    (n.factorial:k)⁻¹ • (rowMap R n).comp (Action.orbit (signed k I n)) := by
  apply tensor_ext
  intro X
  rw [LinearMap.smul_apply,LinearMap.comp_apply,orbit_word,row_eval,average_at,map_sum]
  simp only [map_smul,row_eval]

theorem row_symmetric (R : Table P) (n : ℕ) (π : Equiv.Perm (Fin n))
    (z : Space k (Key I) n) :
    rowMap (average R) n ((signed k I n).act π z) = rowMap (average R) n z := by
  rw [averaged,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,Action.orbit_move]

variable [CharZero k]

abbrev Inv (k I : Type) [Field k] (n : ℕ) := Action.stable (signed k I n)

def polarized (k : Type) [Field k] [CharZero k] (X : Fin n → Key I) : Inv k I n :=
  Action.transfer (signed k I n) ((Action.differences (signed k I n)).mkQ (basisWord k X))

omit [Fintype I] [DecidableEq I] in
theorem polarized_sum (k : Type) [Field k] [CharZero k] (X : Fin n → Key I) :
    (polarized k X).val = ∑ π : Equiv.Perm (Fin n),
      orientation k X π • basisWord k (X ∘ π) :=
  orbit_word k X

theorem fixed_rows (R : Table P) (z : Inv k I n) :
    rowMap (average R) n z.val = rowMap R n z.val := by
  rw [averaged,LinearMap.smul_apply,LinearMap.comp_apply,
    Action.orbit_scale _ z.property,Fintype.card_perm,Fintype.card_fin,map_smul,
    inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero n)]

def evaluate (R : Table P) (n : ℕ) : Inv k I n →ₗ[k] Arrays P :=
  Action.corestrict (signed k I n) (rowMap (average R) n) (row_symmetric R n)

theorem evaluate_word (R : Table P) (X : Fin n → Key I) :
    evaluate R n (polarized k X) = average R (List.ofFn X) := by
  rw [evaluate,polarized,Action.corestrict_pair,row_eval]

theorem evaluate_fixed (R : Table P) (z : Inv k I n) :
    evaluate R n z = (n.factorial:k)⁻¹ • rowMap R n z.val := by
  rw [evaluate,Action.corestrict_fixed,Fintype.card_perm,Fintype.card_fin,fixed_rows]

theorem evaluate_polynomial (R : Table P) (e : PolynomialExchange R)
    (X : Fin n → Key I) (h : ∀ i, 0 ≤ (X i).r) :
    evaluate R n (polarized k X) = R (List.ofFn X) := by
  rw [evaluate_word]
  apply average_eq R e
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact h i

theorem evaluate_at (R : Table P) (w : List (E P)) (e : PolynomialAt R w)
    (X : Fin n → Key I) (h : ∀ i, 0 ≤ (X i).r) :
    evaluate R n (polarized k X) w = R (List.ofFn X) w := by
  rw [evaluate_word]
  apply average_eq_at R w e
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact h i

#print axioms orbit_word
#print axioms averaged
#print axioms row_symmetric
#print axioms polarized_sum
#print axioms fixed_rows
#print axioms evaluate_word
#print axioms evaluate_fixed
#print axioms evaluate_polynomial
#print axioms evaluate_at
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
