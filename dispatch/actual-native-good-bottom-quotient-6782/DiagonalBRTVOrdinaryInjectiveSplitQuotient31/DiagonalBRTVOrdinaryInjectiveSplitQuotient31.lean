import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The actual quotient of an injective module by an embedded
injective module is an injective retract. The splitting uses the
original quotient projection and the retraction of the supplied map. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A L N : Type u} [CommRing A]
variable [AddCommGroup L] [Module A L] [AddCommGroup N] [Module A N]

theorem actualOrdinaryInjectiveRangeQuotient_section31 (i : L →ₗ[A] N)
    (hi : Function.Injective i) (hL : Module.Injective A L) :
    ∃ σ : (N ⧸ LinearMap.range i) →ₗ[A] N, ∀ y, (LinearMap.range i).mkQ (σ y) = y := by
  obtain ⟨r, hr⟩ := hL.out i hi (LinearMap.id : L →ₗ[A] L)
  let U := LinearMap.range i
  let p : N →ₗ[A] N := LinearMap.id - i.comp r
  have hk : U ≤ LinearMap.ker p := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    change i y - i (r (i y)) = 0
    rw [hr]
    exact sub_self (i y)
  let σ := U.liftQ p hk
  refine ⟨σ, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := U.mkQ_surjective y
  change U.mkQ (x-i (r x)) = U.mkQ x
  have hzero : U.mkQ (i (r x)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨r x, rfl⟩
  rw [map_sub, hzero, sub_zero]

theorem actualOrdinaryInjectiveRangeQuotient_injective31 (i : L →ₗ[A] N)
    (hi : Function.Injective i) (hL : Module.Injective A L) (hN : Module.Injective A N) :
    Module.Injective A (N ⧸ LinearMap.range i) := by
  obtain ⟨σ, hσ⟩ := actualOrdinaryInjectiveRangeQuotient_section31 i hi hL
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨u, hu⟩ := hN.out f hf (σ.comp g)
  exact ⟨(LinearMap.range i).mkQ.comp u,
    fun x => (congrArg (LinearMap.range i).mkQ (hu x)).trans (hσ (g x))⟩

#print axioms actualOrdinaryInjectiveRangeQuotient_section31
#print axioms actualOrdinaryInjectiveRangeQuotient_injective31
end HigherReconstruction.FiniteQuotient
