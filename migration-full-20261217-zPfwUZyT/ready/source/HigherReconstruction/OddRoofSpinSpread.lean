import HigherReconstruction.OddRoofSpinPositions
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

def push (k I : Type) [Field k] (b : ℕ) :
    ((Key I →₀ k) ⊗[k] Space k (Key I) b) →ₗ[k] Space k (Key I) (1+b) :=
  TensorProduct.lift (Finsupp.linearCombination k (fun t : Key I =>
    extend k (fun Y : Fin b → Key I => basisWord k (prepend t Y))))

omit [Fintype I] [DecidableEq I] in
theorem push_basis (k : Type) [Field k] (t : Key I) (Y : Fin b → Key I) :
    push k I b (Finsupp.single t 1 ⊗ₜ[k] basisWord k Y) =
    basisWord k (prepend t Y) := by
  rw [push,TensorProduct.lift.tmul,Finsupp.linearCombination_single,one_smul,extend_word]

def spread (k I : Type) [Field k] (b : ℕ) :
    Space k (Key I) (1+b) →ₗ[k] Space k (Key I) (1+b) :=
  ∑ j : Fin (1+b), (signed k I (1+b)).act (spin 1 j)⁻¹

omit [Fintype I] [DecidableEq I] in
theorem push_suffix (k : Type) [Field k] (t : Key I) (Y : Fin b → Key I)
    (σ : Equiv.Perm (Fin b)) :
    push k I b (Finsupp.single t 1 ⊗ₜ[k] ((signed k I b).act σ (basisWord k Y))) =
      (signed k I (1+b)).act (join 1 σ) (basisWord k (prepend t Y)) := by
  rw [act_word,act_word,TensorProduct.tmul_smul,map_smul,push_basis,
    join_sign,orient_id,one_mul,prefix_right,prefix_perm]

omit [Fintype I] [DecidableEq I] in
theorem spread_word (k : Type) [Field k] [CharZero k]
    (t : Key I) (Y : Fin b → Key I) :
    spread k I b (push k I b (Finsupp.single t 1 ⊗ₜ[k] (polarized k Y).val)) =
    (polarized k (prepend t Y)).val := by
  rw [polarized_sum,polarized_sum,← orbit_word,← orbit_word,Action.orbit_apply,Action.orbit_apply,
    positions_sum,spread,LinearMap.sum_apply,TensorProduct.tmul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_sum]
  apply sum_congr rfl
  intro σ _
  rw [push_suffix,(signed k I (1+b)).mul]

omit [Fintype I] [DecidableEq I] in
theorem spread_eq (k : Type) [Field k] [CharZero k]
    (f : Key I →₀ k) (Y : Fin b → Key I) :
    spread k I b (push k I b (f ⊗ₜ[k] (polarized k Y).val)) =
      (graft k I b (f ⊗ₜ[k] (polarized k Y).val)).val := by
  have hf : f = ∑ t ∈ f.support, f t • Finsupp.single t (1:k) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single f).symm
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  rw [TensorProduct.sum_tmul,map_sum,map_sum,map_sum,Submodule.coe_sum]
  apply sum_congr rfl
  intro t _
  rw [← TensorProduct.smul_tmul',map_smul,map_smul,map_smul,Submodule.coe_smul_of_tower,
      spread_word,graft_word]

#print axioms push_basis
#print axioms push_suffix
#print axioms spread_word
#print axioms spread_eq
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
