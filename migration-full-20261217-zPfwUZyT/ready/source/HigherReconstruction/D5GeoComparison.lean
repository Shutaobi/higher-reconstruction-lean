import HigherReconstruction.D5GeoOrdinary

/-!
# Cech comparison over the completed coefficient ring

The comparison is functorial on the chosen representatives. Its additional
geometric premises are exactly the proper duality isomorphisms, finiteness,
the column of the structure summand, and the push map on basic affine opens
off the section.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Cech
open scoped TensorProduct
universe u
variable {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
  {Λ E : Type*} [Ring Λ] [Ring E] [Algebra B Λ] [Algebra B E]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
  {i : Λ →ₐ[B] E} {d₀ : E →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}

theorem retyped (h : Completed R i d₀ d) :
    Augmented (M:=fun n => R ⊗[B] M n) (base R i).toLinearMap
      (d₀.baseChange R) (fun n => (d n).baseChange R) :=
  ⟨h.1.inject,h.1.zero,h.1.one,h.1.higher⟩

end Cech

namespace Ordinary
open Cech FiniteQuotient Standard BalancedModel
universe u v w x

variable (k : Type u) [Field k]
  {R A Γ E : Type u} [CommRing R] [Algebra k R]
  [Ring A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
  [Ring Γ] [Ring E] [Algebra R Γ] [Algebra R E]
  {P : ℕ → Type u} [∀ n, AddCommGroup (P n)] [∀ n, Module R (P n)]
  {O : Type*} [CommRing O]

def Output (i : Γ →ₐ[R] E) (q : Γ →ₐ[R] A) (e : Γ)
    (d₀ : E →ₗ[R] P 0) (d : ∀ n, P n →ₗ[R] P (n+1)) (s : R →+* O) : Prop :=
  ∀ [Module.Finite R i.range]
    {ExtPositive : ℕ → Type v} {F : Trace.Frame R E} {G : ∀ n, Trace.Frame R (P n)},
    Trace.ProperDuality F G i.range ExtPositive d₀ d →
    ∀ {M : Type u} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
      (u : i.range →ₐ[R] Module.End R (R × M)) (j : (R × M) →ₗ[R] i.range),
    (∀ x, u (j x) (1,0) = x) →
    (∀ a, s a = 0 → Function.Bijective (RegularPair.localized a u.toLinearMap)) →
    u (i.rangeRestrict e) = (C R M).e →
    (∀ n, Subsingleton (positive d₀ d n)) ∧
    (∀ n, Subsingleton (ExtPositive n)) ∧
    Module.IsReflexive R i.range ∧
    (Module.Finite R (R × M) ∧ Module.IsReflexive R (R × M)) ∧
    Function.Bijective u ∧ Realizes k i q u

theorem output {i : Γ →ₐ[R] E} {q : Γ →ₐ[R] A} {e : Γ}
    {d₀ : E →ₗ[R] P 0} {d : ∀ n, P n →ₗ[R] P (n+1)}
    {s : R →+* O} {a b : R}
    (ac : Augmented i.toLinearMap d₀ d) (delete : QuotientBy q e)
    (regular : RegularPair a b) (ha : s a = 0) (hb : s b = 0) :
    Output k i q e d₀ d s := by
  intro _ _ _ _ du M _ _ _ _ u j hj off he
  exact finish k ac du hj regular (off a ha) (off b hb) delete he

end Ordinary

end HigherReconstruction.D5Contact.Formal.Geometry
