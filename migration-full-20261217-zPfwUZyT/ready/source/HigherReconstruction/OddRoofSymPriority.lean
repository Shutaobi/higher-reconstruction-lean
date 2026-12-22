import HigherReconstruction.OddRoofSymUnshuffle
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


def precedes (s : Finset (Fin n)) (i j : Fin n) :=
  (j ∈ s → i ∈ s) ∧ ((i ∈ s ↔ j ∈ s) → i < j)

theorem increasing (s : Finset (Fin n)) :
    (Probe.order s).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

theorem pairwise (s : Finset (Fin n)) : (blocks s).Pairwise (precedes s) := by
  rw [blocks,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · exact (increasing s).imp_of_mem
      (fun hx _ h => ⟨fun _ => Probe.order_mem.mp hx,fun _ => h⟩)
  · exact (increasing sᶜ).imp_of_mem
      (fun _ hy h => ⟨fun e => (mem_compl.mp (Probe.order_mem.mp hy) e).elim,fun _ => h⟩)
  intro x hx y hy
  have a := Probe.order_mem.mp hx
  have b := mem_compl.mp (Probe.order_mem.mp hy)
  exact ⟨fun _ => a,fun e => (b (e.mp a)).elim⟩

theorem precedence (s : Finset (Fin n)) {i j : Fin n} (h : i < j) :
    precedes s (unshuffle s i) (unshuffle s j) :=
  List.pairwise_ofFn.mp (by rw [unshuffle_list];exact pairwise s) h

theorem reversed (s : Finset (Fin n)) (i j : Fin n) :
    ((unshuffle s).symm i < (unshuffle s).symm j ∧ j < i) ↔
      (i ∈ s ∧ j ∈ sᶜ ∧ j < i) := by
  constructor
  · rintro ⟨h,e⟩
    have m := precedence s h
    rw [apply_symm_apply,apply_symm_apply] at m
    have a : i ∈ s := by
      by_contra z
      exact e.not_gt (m.2 ⟨fun hi => (z hi).elim,m.1⟩)
    have b : j ∉ s := fun hj => e.not_gt (m.2 ⟨fun _ => hj,m.1⟩)
    exact ⟨a,mem_compl.mpr b,e⟩
  rintro ⟨a,b,e⟩
  refine ⟨?_,e⟩
  have ne : (unshuffle s).symm i ≠ (unshuffle s).symm j :=
    (unshuffle s).symm.injective.ne e.ne'
  refine lt_of_not_ge ?_
  intro z
  have h := precedence s (lt_of_le_of_ne z ne.symm)
  rw [apply_symm_apply,apply_symm_apply] at h
  exact mem_compl.mp b (h.1 a)

#print axioms increasing
#print axioms pairwise
#print axioms precedence
#print axioms reversed
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
