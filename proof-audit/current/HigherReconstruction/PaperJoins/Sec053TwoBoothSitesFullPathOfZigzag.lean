import HigherReconstruction.PaperJoins.Sec053OriginalFreeColumnBoothSiteGivesWholeDsg
import HigherReconstruction.PaperJoins.Sec053OriginalFixedPhiToUnmarkedHypersurface

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar
variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {R' N J : Type} [Fintype J] [DecidableEq J]
    [CommRing R'] [Algebra k R'] [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    {K : Cat.Perfect.{0,1} k} {m : Morse k} {E : Equation k I R} {E' : Equation k J R'}
set_option maxRecDepth 8500 in
set_option maxHeartbeats 1450000 in
/-- The original full quotient zigzag on the two specified sites, not an independently supplied functor. -/
theorem originalTwoBoothSitesFullPathOfZigzag53
    (A : Order k R M) (B : Order k R' N)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (ha : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i))
    (hb : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH i))
    (z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k))) :
    Nonempty (Cat.Path sa.sg sb.sg) := by
  obtain ⟨s⟩ := originalFreeColumnBoothSiteGivesWholeDsg53 A sa ha
  obtain ⟨t⟩ := originalFreeColumnBoothSiteGivesWholeDsg53 B sb hb
  exact originalBoothPair_fullPath53 K z s t

#print axioms originalTwoBoothSitesFullPathOfZigzag53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
