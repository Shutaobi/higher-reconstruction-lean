import HigherReconstruction.OddRoofSquareSupport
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

namespace Bar
namespace Square


variable [CharZero k] {M : Key I → Prop}

theorem splice_closed (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (hm : Closed W M) (X : Fin 2 → Key I) (Y : Fin b → Key I)
    (hX : ∀ i, M (X i)) (hY : ∀ i, M (Y i)) :
    splice hw k o b ((polarized k X).val ⊗ₜ[k] (polarized k Y).val) ∈
      domain k M (1+b) := by
  rw [splice_word]
  apply Submodule.sum_mem
  intro t ht
  by_cases h : Weight.entry t (pair o k (X 0) (X 1)) = 0
  · rw [h,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have e := (lane_iff hw).mp ht
  have h₀ := hm _ _ t (hX 0) (hX 1) (additive_period o _ _ t h) e.1 e.2
  exact polarized_supported k M _ (prepend_mem h₀ hY)

theorem insert_word_closed (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (hm : Closed W M) (X : Fin (2+b) → Key I)
    (hX : ∀ i, M (X i)) :
    insertQ hw k o b (polarized k X) ∈ domain k M (1+b) := by
  rw [insertQ,LinearMap.comp_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    deconcatenate,map_sum]
  apply Submodule.sum_mem
  intro τ _
  rw [map_smul]
  apply Submodule.smul_mem
  exact splice_closed hw k o hm _ _ (fun _ => hX _) (fun _ => hX _)

theorem insert_closed (hw : 1 < W) (o : Weight.Labels I) (hm : Closed W M)
    (z : Inv k I (2+b)) (hz : Supported M z) :
    Supported M (insertQ hw k o b z) := by
  change insertQ hw k o b z ∈ domain k M (1+b)
  rw [expansion z,map_smul,map_sum]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro X hX
  rw [map_smul]
  exact Submodule.smul_mem _ _ (insert_word_closed hw k o hm X (hz X hX))

theorem insert_polynomial (hw : 1 < W) (o : Weight.Labels I) (z : Inv k I (2+b))
    (hz : Supported (fun t => 0 ≤ t.r) z) :
    Supported (fun t => 0 ≤ t.r) (insertQ hw k o b z) :=
  insert_closed hw o (closed_polynomial W) z hz

theorem insert_positive (hw : 1 < W) (o : Weight.Labels I) (z : Inv k I (2+b))
    (hz : Supported (fun t => 1 ≤ wt W t) z) :
    Supported (fun t => 1 ≤ wt W t) (insertQ hw k o b z) :=
  insert_closed hw o (closed_positive W) z hz

#print axioms splice_closed
#print axioms insert_word_closed
#print axioms insert_closed
#print axioms insert_polynomial
#print axioms insert_positive
end Square
end Bar
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
