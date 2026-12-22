import HigherReconstruction.OddRoofSymUnsign
import Mathlib.Data.List.Sort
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


/-- Both blocks of the permutation are increasing in the source order. -/
structure Ordered (p : ℕ) (π : Equiv.Perm (Fin n)) : Prop where
  bound : p ≤ n
  front : ((List.ofFn π).take p).Pairwise (· < ·)
  back : ((List.ofFn π).drop p).Pairwise (· < ·)

def extract (p : ℕ) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  ((List.ofFn π).take p).toFinset

theorem front_eq (s : Finset (Fin n)) :
    (List.ofFn (unshuffle s)).take s.card = Probe.order s := by
  rw [unshuffle_list,blocks,← order_length s,List.take_left]

theorem back_eq (s : Finset (Fin n)) :
    (List.ofFn (unshuffle s)).drop s.card = Probe.order sᶜ := by
  rw [unshuffle_list,blocks,← order_length s,List.drop_left]

theorem ordered (s : Finset (Fin n)) : Ordered s.card (unshuffle s) := by
  refine ⟨by simpa using card_le_univ s,?_,?_⟩
  · rw [front_eq];exact increasing s
  rw [back_eq];exact increasing sᶜ

theorem extract_unshuffle (s : Finset (Fin n)) :
    extract s.card (unshuffle s) = s := by
  rw [extract,front_eq]
  ext i
  simp [Probe.order_mem]

theorem permutation_distinct (π : Equiv.Perm (Fin n)) : (List.ofFn π).Nodup := by
  rw [List.ofFn_eq_map]
  exact (List.nodup_finRange n).map π.injective

variable {p₀ : ℕ}

theorem Ordered.card (h : Ordered p₀ π) : (extract p₀ π).card = p₀ := by
  rw [extract,List.toFinset_card_of_nodup ((permutation_distinct π).take),
    List.length_take,List.length_ofFn,min_eq_left h.bound]

theorem outside_front (p : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ (extract p π)ᶜ ↔ i ∈ (List.ofFn π).drop p := by
  rw [mem_compl,extract,List.mem_toFinset]
  have y : i ∈ (List.ofFn π).take p ++ (List.ofFn π).drop p := by
    rw [List.take_append_drop,List.mem_ofFn]
    exact π.surjective i
  have d : ((List.ofFn π).take p ++ (List.ofFn π).drop p).Nodup := by
    rw [List.take_append_drop]
    exact permutation_distinct π
  exact ⟨fun hx => (List.mem_append.mp y).resolve_left hx,
    fun hy hx => List.disjoint_of_nodup_append d hx hy⟩

theorem Ordered.recover (h : Ordered p₀ π) : unshuffle (extract p₀ π) = π := by
  have e : Probe.order (extract p₀ π) = (List.ofFn π).take p₀ := by
    apply List.Sorted.eq_of_mem_iff (r:=(· < ·)) (increasing _) h.front
    intro i
    rw [Probe.order_mem,extract,List.mem_toFinset]
  have f : Probe.order (extract p₀ π)ᶜ = (List.ofFn π).drop p₀ := by
    apply List.Sorted.eq_of_mem_iff (r:=(· < ·)) (increasing _) h.back
    intro i
    rw [Probe.order_mem,outside_front]
  exact Equiv.ext (fun i => congrFun (List.ofFn_injective (by
    rw [unshuffle_list,blocks,e,f,List.take_append_drop])) i)

#print axioms ordered
#print axioms extract_unshuffle
#print axioms Ordered.card
#print axioms outside_front
#print axioms Ordered.recover
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
