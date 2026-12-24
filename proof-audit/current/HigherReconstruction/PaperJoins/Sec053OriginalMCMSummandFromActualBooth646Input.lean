import HigherReconstruction.NQBooth
import HigherReconstruction.IJActive
import HigherReconstruction.DiagonalSelectedTwIntrinsic
import HigherReconstruction.PaperJoins.Sec053OriginalFreeColumnBoothSiteGivesWholeDsg

/-! Booth 6.4.6 is the nonpositive comparison for the singularity functor
on the actual free-column generator, not Corollary 3.2.4's Tor group
description. Check the genuine MCM hypothesis on the ORIGINAL summand
M by the split summand of the NCCR generator. Then consume the existing
BoothSite.Nonpositive input only at that exact site. No arbitrary
BoothSite arrow is claimed to be a canonical singularity functor. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open PrimeGrowth.Hypersurface

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M]
    (A : Order k R M)

include A

/-- The actual nonfree summand is nonzero by the original singular-order
support calculation. The regular sequence of R⊕M restricts along the actual
split inclusion/projection of M; no auxiliary MF choice is required. -/
theorem originalBoothMCMDirectSummand53 :
    Depth.AtLeast R M 3 := by
  letI := A.nonzero
  obtain ⟨l,h,mx,t⟩ := A.mcm
  have w := Depth.Trace.retract (LinearMap.inr R R M) (LinearMap.snd R R M) rfl l t.1
  exact ⟨l,h,mx,Depth.Trace.regular_of_weak mx w⟩

variable [CharZero k] {I : Type} [Fintype I] [DecidableEq I]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}

/-- The exact literature Booth646 input is tested on the actual map
sa.src.f.thenMap (sa.arrow.endMap sa.Q); its field-of-definition MCM
condition is now supplied from the given NCCR's original summand. -/
theorem originalBooth646OnOriginalMCM53 (sa : BoothSite E M K m)
    (published : sa.Nonpositive 3) :
    ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i) :=
  published ((three_chains (A:=R)).mpr A.dim) (originalBoothMCMDirectSummand53 A)

#print axioms originalBoothMCMDirectSummand53
#print axioms originalBooth646OnOriginalMCM53
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
