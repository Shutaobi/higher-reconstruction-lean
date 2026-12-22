import HigherReconstruction.OddRoofPowerRead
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

/-- Coordinates on the actual ordered tensor space, prior to taking any
quotient or fixing signs. -/
def coeffs (z : Inv k I n) : (Fin n → Key I) →₀ k :=
  (coordinates k (Key I) n).symm z.val

def Supported (D : Key I → Prop) (z : Inv k I n) : Prop :=
  ∀ X ∈ (coeffs z).support, ∀ i, D (X i)

variable [CharZero k]
omit [Fintype I] [DecidableEq I] in
theorem polarized_supported (k : Type) [Field k] [CharZero k] (D : Key I → Prop)
    (X : Fin n → Key I) (hX : ∀ i, D (X i)) : Supported D (polarized k X) := by
  intro Y hy i
  by_contra hi
  apply (Finsupp.mem_support_iff.mp hy)
  rw [coeffs,polarized_sum,map_sum]
  simp only [map_smul,coordinates_word,Finsupp.finset_sum_apply,Finsupp.smul_apply]
  apply sum_eq_zero
  intro σ _
  have ne : X ∘ σ ≠ Y := fun e => hi (e ▸ (show D ((X ∘ σ) i) from hX _))
  rw [Finsupp.single_eq_of_ne (Ne.symm ne),smul_zero]

omit [Fintype I] [DecidableEq I] in
theorem expansion (z : Inv k I n) :
    z = (n.factorial:k)⁻¹ • ∑ X ∈ (coeffs z).support, (coeffs z) X • polarized k X := by
  have h : encode k (Key I) n (coeffs z) = z.val := (coordinates k (Key I) n).apply_symm_apply z.val
  have e := congrArg (Action.orbit (signed k I n)) h
  rw [encode,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,
    Action.orbit_scale _ z.property,Fintype.card_perm,Fintype.card_fin] at e
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower,polarized_sum]
  simp only [map_smul,orbit_word] at e
  rw [e,inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero n)]

omit [Fintype I] [DecidableEq I] in
theorem on_tensors (D : Key I → Prop) (F G : Inv k I n →ₗ[k] V) :
    (∀ X : Fin n → Key I, (∀ i, D (X i)) → F (polarized k X) = G (polarized k X)) ↔
    (∀ z : Inv k I n, Supported D z → F z = G z) := by
  constructor
  · intro h z hz
    rw [expansion z,map_smul,map_smul,map_sum,map_sum]
    apply congrArg ((n.factorial:k)⁻¹ • ·)
    apply sum_congr rfl
    intro X hX
    rw [map_smul,map_smul,h X (hz X hX)]
  exact fun h X hX => h _ (polarized_supported k D X hX)

#print axioms polarized_supported
#print axioms expansion
#print axioms on_tensors
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
