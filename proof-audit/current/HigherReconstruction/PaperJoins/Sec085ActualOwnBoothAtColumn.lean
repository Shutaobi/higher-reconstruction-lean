import HigherReconstruction.PaperJoins.Sec053OriginalMCMSummandFromActualBooth646Input
import HigherReconstruction.D5GeoPointCited
import HigherReconstruction.PaperJoins.Sec085ActualClosedSideWithoutLegacyMarkedData

/-! The literal supplied Booth component, with its exact finite right
column dictionary, taken as a typed AtColumn before any MF/Orlov
application. The underlying V/e of BoothSite.supply are literally
Column R M / evaluation R M by MZSelected.realize. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry PeriodFold IsLocalRing
open ResidueDual ResidueDual.Node.Chart PeifferLinear PeifferBridge TwoTerm
open PeifferBar.Adjoined.Modifying.OneCurve.Four
open PrimeGrowth.Hypersurface Characteristic.K.HExt.Polar
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000
variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
attribute [local instance] Original.add Original.mod Original.finite
local instance : Module.Finite R (FreeComponent.Column R M) :=
  ExactImage.finiteColumn R M

def actualOwnBoothAtColumn85
    (A : Order k R M) (sa : BoothSite E M K m)
    (pa : sa.Nonpositive 3) (oa : Models.Classification E sa.sg sa.Γ) :
    FreeComponent.AtColumn K R M :=
  (sa.supply pa ((three_chains (A:=R)).mpr A.dim)
    (originalBoothMCMDirectSummand53 A)
    (Models.order_of_cm E sa.sg sa.Γ A.base_depth oa)).component

#print axioms actualOwnBoothAtColumn85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
