import HigherReconstruction.D5GeoDualSections

/-!
# The stable-algebra conclusion after the geometric comparison

The output specifies the map on every representative: no arbitrary
identification of the stable algebra with the deletion is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Ordinary
open Cech FiniteQuotient Standard BalancedModel
universe u

variable (k : Type u) [Field k]
  {R M A Γ E : Type u} [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [Ring A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
  [Ring Γ] [Ring E] [Algebra R Γ] [Algebra R E]
  {P : ℕ → Type u} [∀ n, AddCommGroup (P n)] [∀ n, Module R (P n)]
  {i : Γ →ₐ[R] E} {d₀ : E →ₗ[R] P 0} {d : ∀ n, P n →ₗ[R] P (n+1)}
  {ExtPositive : ℕ → Type*} {F : Trace.Frame R E} {G : ∀ n, Trace.Frame R (P n)}
  {q : Γ →ₐ[R] A} {e : Γ}
  {u : i.range →ₐ[R] Module.End R (R × M)} {j : (R × M) →ₗ[R] i.range}

def Realizes (i : Γ →ₐ[R] E) (q : Γ →ₐ[R] A)
    (u : i.range →ₐ[R] Module.End R (R × M)) : Prop :=
  ∃ φ : Stable R M ≃ₐ[k] A, ∀ x : Γ,
    φ.symm (q x) = Ideal.Quotient.mk (freeIdeal R M) (clip (u (i.rangeRestrict x)))

set_option maxHeartbeats 640000 in
theorem finish [Module.Finite R i.range]
    (ac : Augmented i.toLinearMap d₀ d)
    (du : Trace.ProperDuality F G i.range ExtPositive d₀ d)
    (hj : ∀ x, u (j x) (1,0) = x)
    {a b : R} (regular : RegularPair a b)
    (ha : Function.Bijective (RegularPair.localized a u.toLinearMap))
    (hb : Function.Bijective (RegularPair.localized b u.toLinearMap))
    (delete : QuotientBy q e) (he : u (i.rangeRestrict e) = (C R M).e) :
    (∀ n, Subsingleton (positive d₀ d n)) ∧
    (∀ n, Subsingleton (ExtPositive n)) ∧
    Module.IsReflexive R i.range ∧
    (Module.Finite R (R × M) ∧ Module.IsReflexive R (R × M)) ∧
    Function.Bijective u ∧ Realizes k i q u := by
  letI : Module.IsReflexive R i.range := Cech.reflexive ac du
  exact ⟨no_positive ac,Trace.higher_vanish du (sections ac),inferInstance,
    summand ac du j (Local.evaluate u) (Local.column_split u j hj),
    regular.push_bijective j (Local.column_injective i u j hj) u ha hb.2,
    Local.stable k i u j q ac.inject hj regular ha hb delete he,
    Local.stable_inv k i ac.inject u j hj regular ha hb q delete he⟩

end Ordinary

end HigherReconstruction.D5Contact.Formal.Geometry
