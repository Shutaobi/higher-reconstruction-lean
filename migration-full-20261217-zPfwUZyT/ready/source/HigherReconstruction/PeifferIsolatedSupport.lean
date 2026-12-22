import HigherReconstruction.PeifferRegularCriterion

/-! # Isolated support implies the actual contraction algebra is finite over k
The condition used on M is only local freeness at every nonmaximal prime.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
open IsLocalRing ResidueDual.Series
universe u
variable {T M : Type u} [CommRing T] [IsLocalRing T] [AddCommGroup M] [Module T M]

def isolated (h : FreeOff M {maximalIdeal T}) : Locus T M where
  singular := {maximalIdeal T}
  dim := by
    intro P Q N _ _ _ hp hq _ lt _
    exact (ne_of_lt lt) ((Set.mem_singleton_iff.mp hp).trans (Set.mem_singleton_iff.mp hq).symm)
  regular := h

theorem closed_finite (k A : Type u) [Field k] [Ring A] [Algebra k A]
    [Algebra k T] [Algebra T A] [IsScalarTower k T A] [IsNoetherianRing T] [Module.Finite T A]
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (support : ∀ P : Ideal T, P.IsPrime → supportIdeal T A ≤ P → P = maximalIdeal T) :
    Module.Finite k A := by
  obtain ⟨n,hn⟩ := contains_max_pow (supportIdeal T A) support
  haveI : Module.Finite k (A ⧸ fibre k A (0:T)) :=
    fibre_from_power res (hn.trans le_sup_left)
  apply Module.Finite.of_injective (fibre k A (0:T)).mkQ
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h : x ∈ fibre k A (0:T) := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨y,hy⟩ := h
  exact hy.symm.trans (zero_smul T y)

namespace Standard
attribute [local instance] Corner.finite

theorem isolated_finite (k : Type u) [Field k] [Algebra k T] [Module k M]
    [IsScalarTower k T M] [IsNoetherianRing T] [IsDomain T] [Module.Finite T M]
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (h : FreeOff M {maximalIdeal T}) : Module.Finite k ((C T M).A k) := by
  apply closed_finite k _ res
  intro P hp hs
  exact (C T M).support k (isolated h).generator P hs

#print axioms isolated_finite
end Standard
end HigherReconstruction.FiniteQuotient

