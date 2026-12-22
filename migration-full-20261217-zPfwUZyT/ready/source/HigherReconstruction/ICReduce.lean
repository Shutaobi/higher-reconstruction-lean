import HigherReconstruction.IACut
import HigherReconstruction.HEPair

/-!
# The actual endomorphism ring reduction for a semilinear principal quotient
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 26000
variable {R S U V : Type u} [CommRing R] [CommRing S]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module S V]
    {t : R} {σ : R →+* S} {q : U →ₛₗ[σ] V}


/-- The literal semilinear cut by a single parameter. -/
structure QuotMap (t : R) {σ : R →+* S} (q : U →ₛₗ[σ] V) : Prop where
  scalars : Function.Surjective σ
  onto : Function.Surjective q
  ker : ∀ a, q a = 0 ↔ ∃ b, t • b = a

namespace QuotMap
variable (p : QuotMap t q)
include p

theorem on_endo (a : Module.End R U) :
    ∃ b : Module.End S V, ∀ x, b (q x) = q (a x) := by
  choose r hr using p.onto
  let b (y : V) := q (a (r y))
  have e (x : U) : b (q x) = q (a x) := by
    obtain ⟨z,hz⟩ := (p.ker (r (q x) - x)).mp (by rw [map_sub,hr,sub_self])
    apply sub_eq_zero.mp
    change q (a (r (q x))) - q (a x) = 0
    rw [←map_sub,←map_sub,←hz,map_smul]
    exact (p.ker _).mpr ⟨a z,rfl⟩
  refine ⟨{toFun := b, map_add' := ?_, map_smul' := ?_},e⟩
  · intro x y
    obtain ⟨x,rfl⟩ := p.onto x
    obtain ⟨y,rfl⟩ := p.onto y
    rw [←map_add,e,e,e,map_add,map_add]
  · intro c x
    obtain ⟨c,rfl⟩ := p.scalars c
    obtain ⟨x,rfl⟩ := p.onto x
    change b (σ c • q x) = σ c • b (q x)
    rw [←map_smulₛₗ,e,e,map_smul,map_smulₛₗ]

theorem reduction :
    ∃ ρ : Module.End R U →+* Module.End S V, ∀ a x, ρ a (q x) = q (a x) := by
  choose r hr using p.on_endo
  refine ⟨{ toFun := r, map_add' := ?_, map_zero' := ?_, map_mul' := ?_, map_one' := ?_},hr⟩
  · apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := p.onto y
    exact hr 1 x
  · intro a b
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := p.onto y
    change r (a*b) (q x) = r a (r b (q x))
    rw [hr,hr,hr];rfl
  · apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := p.onto y
    change r 0 (q x) = 0
    rw [hr];exact map_zero q
  · intro a b
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := p.onto y
    change r (a+b) (q x) = r a (q x) + r b (q x)
    rw [hr,hr,hr]
    exact map_add q _ _

#print axioms on_endo
#print axioms reduction
end QuotMap

end HigherReconstruction.FiniteQuotient.Central

