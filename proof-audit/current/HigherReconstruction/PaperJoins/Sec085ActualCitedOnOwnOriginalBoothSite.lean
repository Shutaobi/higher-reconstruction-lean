import HigherReconstruction.PaperJoins.Sec053OriginalMCMSummandFromActualBooth646Input
import HigherReconstruction.D5GeoPointCited
import HigherReconstruction.PaperJoins.Sec085ActualClosedSideWithoutLegacyMarkedData

/-! The same BoothSite used by original ring reconstruction can supply
the Cited packet of the actual geometric side. Only the ordinary
transfer, restriction and Matlis literature data are provided.
The target L and comparison map are DEFINED by this site's literal
free-column functor. Thus a later path/Over is for this very Booth,
not an independently chosen algebra or an equality hypothesis. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry PeriodFold IsLocalRing
open ResidueDual ResidueDual.Node.Chart OneCurve.Four PeifferLinear PeifferBridge TwoTerm
open PrimeGrowth.Hypersurface Characteristic.K.HExt.Polar
attribute [local instance] Original.add Original.mod Original.finite
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
private abbrev ownCitedRestrictionType85 {k Λ : Type} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0] :=
  NCCR.Restriction (presentation W) W.words.fragment.q

variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
variable [Nontrivial ((C R M).A k)]

def actualCitedOnOwnOriginalBoothSite85
    (A : Order k R M) (sa : BoothSite E M K m)
    (pa : sa.Nonpositive 3) (oa : Models.Classification E sa.sg sa.Γ)
    (transfer : NCCR.Transfer (presentation ((C R M).data k)))
    (bcl : ownCitedRestrictionType85 ((C R M).data k))
    (V : Type) [AddCommGroup V] [Module k V] [Module R V]
    [IsScalarTower k R V] [Module.Injective R V]
    (hull : Matlis.Seed k (maximalIdeal R) V)
    (iw : NCCR.RightMatlisCY R k (Module.End R (R×M)) V) :
    PeriodFold.Cited ((C R M).data k) R := by
  let a := sa.supply pa ((three_chains (A:=R)).mpr A.dim)
    (originalBoothMCMDirectSummand53 A) (Models.order_of_cm E sa.sg sa.Γ A.base_depth oa)
  exact {
    transfer := transfer
    bcl := bcl
    E := V
    hull := hull
    iw := iw
    L := a.component.endpoint
    booth := a.component.booth }

#print axioms actualCitedOnOwnOriginalBoothSite85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
