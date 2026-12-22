import HigherReconstruction.OddRoofPowerPrefix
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

variable [CharZero k]
/-- Insert a single key and polarize. A polarized remainder has b! summands,
hence divide by b!, not by (b+1)! and not by 2. -/
def graft (k I : Type) [Field k] [CharZero k] (b : ℕ) :
    ((Key I →₀ k) ⊗[k] Space k (Key I) b) →ₗ[k] Inv k I (1+b) :=
  (b.factorial:k)⁻¹ • TensorProduct.lift
    (Finsupp.linearCombination k (fun t : Key I =>
      extend k (fun Y : Fin b → Key I => polarized k (prepend t Y))))

omit [Fintype I] [DecidableEq I] in
theorem graft_basis (k : Type) [Field k] [CharZero k] (t : Key I)
    (Y : Fin b → Key I) :
    graft k I b (Finsupp.single t 1 ⊗ₜ[k] basisWord k Y) =
      (b.factorial:k)⁻¹ • polarized k (prepend t Y) := by
  rw [graft,LinearMap.smul_apply,TensorProduct.lift.tmul,Finsupp.linearCombination_single,
    one_smul,extend_word]

omit [Fintype I] [DecidableEq I] in
theorem graft_word (k : Type) [Field k] [CharZero k] (t : Key I)
    (Y : Fin b → Key I) :
    graft k I b (Finsupp.single t 1 ⊗ₜ[k] (polarized k Y).val) =
      polarized k (prepend t Y) := by
  rw [polarized_sum,TensorProduct.tmul_sum,map_sum]
  simp only [TensorProduct.tmul_smul,map_smul,graft_basis]
  conv_lhs =>
    enter [2,σ]
    rw [smul_comm,polarized_prefix]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,← Nat.cast_smul_eq_nsmul k,
     smul_inv_smul₀ (by exact_mod_cast Nat.factorial_ne_zero b)]

theorem graft_read (R : Table P) (t : Key I) (Y : Fin b → Key I) :
    evaluate R (1+b) (graft k I b (Finsupp.single t 1 ⊗ₜ[k] (polarized k Y).val)) =
      average R (t::List.ofFn Y) := by
  rw [graft_word,evaluate_word,prefix_list]

#print axioms graft_basis
#print axioms graft_word
#print axioms graft_read
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
