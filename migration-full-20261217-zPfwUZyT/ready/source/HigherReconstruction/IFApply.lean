import HigherReconstruction.IFCite
import HigherReconstruction.PeifferExtCyclic

/-!
# From the named finite-length input to normalized bar duality with the same right action
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.IW
open HHPrimitive HHPrimitive.COS HHBarMap HHArityCone
open FiniteQuotient Matlis IsLocalRing
universe u
set_option maxRecDepth 4200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 35000
variable {k R Λ E : Type u} [Field k] [CommRing R] [Ring Λ] [Nontrivial Λ]
    [Algebra k R] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ] [IsLocalRing R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]


open D5Contact.Formal.Geometry FiniteQuotient.Recognition.Periodic

variable [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Module.Finite R Λ] [Module.Injective R E]

theorem Criterion.apply {S P : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra S R] [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.IsReflexive R P]
    (iw : Criterion k) (sys : Depth.Parameters S 4) (h : Hyp S R) (nor : Height.Normal R)
    (dim : PrimeGrowth.Three R) (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (e : Λᵐᵒᵖ ≃ₐ[R] Module.End R P) (mcm : Depth.AtLeast R (Module.End R P) 3)
    (third : ThirdProjective Λᵐᵒᵖ) (seed : Matlis.Seed k (maximalIdeal R) E) :
    RightMatlisCY R k Λ E := by
  have bound : ThreeBound R Λᵐᵒᵖ := ThirdProjective.finite _ _ third
  have lengths := iw S R P Λ E sys h nor dim res e mcm bound seed
  exact on_bar third lengths

#print axioms Criterion.apply

end HigherReconstruction.PeifferBar.NCCR.IW

