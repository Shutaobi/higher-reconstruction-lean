import HigherReconstruction.IIReflexive
import HigherReconstruction.IISection
import HigherReconstruction.FJLocus
import HigherReconstruction.IFApply
import HigherReconstruction.IHWitness

/-!
# Ordinary hypotheses of §5.3 at the actual generator, before any dg input
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



/-- The dimension ≤1 hypothesis refers to the singular primes themselves.
No already-proved free-locus assertion about the given generator is an input. -/
def singularPrimes (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] : Set (Ideal R) :=
  {q | ∃ h : q.IsPrime, letI := h; ¬ regularSystem q}

/-- A normal, singular complete local hypersurface with its dimension
and residue data, and the depth and ordinary right global-dimension
conditions of an NCCR on R⊕M.  Completeness is a typeclass at use.
We do not assume reflexivity, a Matlis module, a dg comparison, or CY. -/
structure Order (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] where
  S : Type u
  [ring : CommRing S]
  [localRing : IsLocalRing S]
  [noetherian : IsNoetherianRing S]
  [domain : IsDomain S]
  [quotient : Algebra S R]
  sys : Depth.Parameters S 4
  eqn : Hyp S R
  normal : Height.Normal R
  dim : PrimeGrowth.Three R
  res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R))
  singular : ¬ regularSystem (maximalIdeal R)
  small : DimensionAtMostOne (singularPrimes R)
  depth : Depth.AtLeast R (Module.End R (R × M)) 3
  third : ThirdProjective (Module.End R (R × M))ᵐᵒᵖ

attribute [instance] Order.ring Order.localRing Order.noetherian Order.domain Order.quotient

namespace Order
variable (A : Order k R M) [Module.Finite R M]

include A in
theorem bounds : ThreeBound R (Γ)ᵐᵒᵖ := ThirdProjective.finite _ _ A.third

include A in
theorem mcm : Depth.AtLeast R (R × M) 3 := Depth.generator A.depth

include A in
theorem reflexive : Module.IsReflexive R (R × M) :=
  mcm_reflexive A.eqn A.sys A.mcm

include A in
theorem variance : Module.IsReflexive R Vᵛ ∧ Depth.AtLeast R (Module.End R Vᵛ) 3 ∧
    ∃ θ : (Γ)ᵐᵒᵖ ≃ₐ[R] Module.End R Vᵛ,
      ∀ a f x, θ (MulOpposite.op a) f x = f (a x) := by
  letI := A.reflexive
  exact ⟨inferInstance,Depth.transpose A.depth,DualEnd.opposite R (R × M),
    DualEnd.opposite_apply R (R × M)⟩

#print axioms bounds
#print axioms mcm
#print axioms reflexive
#print axioms variance
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

