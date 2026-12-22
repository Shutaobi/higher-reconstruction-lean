import HigherReconstruction.IFResolved
import HigherReconstruction.HUBase
import HigherReconstruction.FLParameter
import HigherReconstruction.FEMove

/-!
# Iyama–Wemyss 2.20, 2.22(2), 2.19(1), and 2.18: exact external duality instance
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

/-- Named *external* input, intentionally universal, not a claim proved here.
The regular local ambient and principal non-zero-divisor present a
Gorenstein local hypersurface; the normality, dimension, depth and
finite-global-dimension hypotheses are separate.  The supplied transpose
identifies the algebra acting on right modules, not its opposite.
The duality output is on finite-length modules and bounded K-projective
resolutions; it is not a statement about the derived contraction algebra. -/
def Criterion (k : Type u) [Field k] : Prop :=
  ∀ (S R : Type u) [CommRing S] [CommRing R] [Algebra S R] [Algebra k R]
    [IsNoetherianRing S] [IsLocalRing S] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.IsReflexive R P]
    (Λ : Type u) [Ring Λ] [Nontrivial Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [Module.Finite R Λ]
    (E : Type u) [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]
    [Module.Injective R E],
    Depth.Parameters S 4 → Hyp S R → Height.Normal R → PrimeGrowth.Three R →
    Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)) →
    (Λᵐᵒᵖ ≃ₐ[R] Module.End R P) →
    Depth.AtLeast R (Module.End R P) 3 →
    ThreeBound R Λᵐᵒᵖ →
    Matlis.Seed k (maximalIdeal R) E →
    OnLengths R k Λ E

#print axioms Criterion

end HigherReconstruction.PeifferBar.NCCR.IW

