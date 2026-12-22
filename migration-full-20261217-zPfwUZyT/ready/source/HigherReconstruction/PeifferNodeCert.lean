import HigherReconstruction.PeifferNodeOddIso
import HigherReconstruction.PeifferNodeAuslander
import HigherReconstruction.PeifferNodeEquation
import HigherReconstruction.PeifferNodeNoFree

/-! # Complete invariants of the actual h-adjoined crossed extension for the node
A finite record keeps the concrete endomorphism ambient implicit,
avoiding re-elaboration of the iterated power-series ring in every field.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]
open PeifferBar
set_option maxHeartbeats 1600000

structure Computation (W : IdempotentWords k Λ) where
  even : W.fragment.H0 ≃ₐ[k] O k
  odd : LinearMap.ker W.bd ≃ₗ[k] O k
  lower : W.fragment.Hminus ≃ₗ[k] O k
  same : ∀ x, lower x = odd (W.fragment.identify x)
  bimodule : ∀ s : W.fragment.extension.Choice,
    FixedPhi.Change (Kernel.actions s) (regular k) even
  on_kernel : ∀ (s : W.fragment.extension.Choice) (x : LinearMap.ker W.bd),
    (bimodule s).coeff.e x = odd x
  exists_sections : Nonempty W.fragment.extension.Choice
  odd_nonzero : Nontrivial (LinearMap.ker W.bd)
  obstruction_vanishes : ∀ s : W.fragment.extension.Choice, Subsingleton (Kernel.actions s).HH3
  first_zero : ∀ s t : W.fragment.extension.Choice, W.fragment.extension.cls s t = 0

variable [NeZero (2:k)]

def compute {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)
    (P : r.Axes) : Computation W where
  even := Y.series
  odd := Y.odd P
  lower := Y.lower P
  same _ := rfl
  bimodule := Y.bimodule P
  on_kernel _ _ := rfl
  exists_sections := by
    letI : Nontrivial W.fragment.H0 :=
      ⟨Y.series.symm 0,Y.series.symm 1,Y.series.symm.injective.ne zero_ne_one⟩
    exact W.fragment.extension.choices_exist
  odd_nonzero := Y.alternating_nonzero P
  obstruction_vanishes := Y.all_zero P
  first_zero := Y.first_zero P

namespace Reflection
attribute [local instance] ownAlgebra
set_option maxHeartbeats 450000

def result {r : Reflection k S} (P : r.Axes) : Computation r.words :=
  compute (auslander P) P
end Reflection

def nodeComputed (k : Type u) [Field k] [NeZero (2:k)] := Reflection.result (axes k)

#print axioms compute
#print axioms nodeComputed
end HigherReconstruction.ResidueDual.Node
