import HigherReconstruction.IJOrder
import HigherReconstruction.PeifferGenerator
import HigherReconstruction.HJFinite

/-! The ordinary Order condition follows from the genuine geometric
free-off locus of the same generator, its depth and its already proved
third-projective condition. Prove the support and singular-prime
argument with an abstract R to use the ordinary canonical End module
and opposite algebra instances from Order.bounds. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Series
universe u
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
variable {k R M S : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S] [Algebra S R]
variable [Nontrivial ((Standard.C R M).A k)]

def orderFromSameActualLocusAndThird85
    (eqn : Hyp S R) (sys : Depth.Parameters S 4)
    (normal : Height.Normal R) (dim : PrimeGrowth.Three R)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (dep : Depth.AtLeast R (Module.End R (R×M)) 3)
    (third : ThirdProjective (Module.End R (R×M))ᵐᵒᵖ)
    (B : Locus R M) : Order k R M := by
  letI : Module.Finite R (R×M) := Fibre.McKay.finite_pair
  have gd : ThreeBound R (Module.End R (R×M))ᵐᵒᵖ := ThirdProjective.finite _ _ third
  have mcm : Depth.AtLeast R (R×M) 3 := Depth.generator dep
  have outside (q : Ideal R) (hq : q ∈ singularPrimes R) :
      q ∈ B.singular := by
    obtain ⟨primeq,nreg⟩ := hq
    letI := primeq
    exact (Standard.C R M).support k B.generator q
      ((support_system eqn sys mcm k gd q).mpr nreg)
  have maxmem : supportIdeal R ((Standard.C R M).A k) ≤ maximalIdeal R := by
    apply le_maximalIdeal
    intro ht
    have oneMem : (1:R) ∈ supportIdeal R ((Standard.C R M).A k) := by rw [ht]; trivial
    change algebraMap R ((Standard.C R M).A k) 1 = 0 at oneMem
    exact one_ne_zero ((map_one (algebraMap R ((Standard.C R M).A k))).symm.trans oneMem)
  refine {
    S := S
    sys := sys
    eqn := eqn
    normal := normal
    dim := dim
    res := res
    singular := (support_system eqn sys mcm k gd _).mp maxmem
    small := ?_
    depth := dep
    third := third }
  intro q q' q'' h h' h'' mem mem' mem'' lt lt'
  exact B.dim q q' q'' h h' h'' (outside q mem) (outside q' mem') (outside q'' mem'') lt lt'

#print axioms orderFromSameActualLocusAndThird85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
