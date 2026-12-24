import HigherReconstruction.PaperJoins.Sec051OriginalCechSandwichAtNativeLayers
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M]
variable {t : R} {P : Pack k ((Standard.C R M).A k)}
attribute [local instance] cechKModule51
variable (s : OriginalMCMCoefficientStatement51 k R M P t)

-- Inferred remaining statement, rather than unifying it against the same
-- high-dimensional dependent H0 record a second time.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
def originalLiteralCechDualSandwichLaw51 (a b : ((Standard.C R M).A k)) :=
  pairingSandwichViaLayers51
    (H:=(COS.H (full ((Standard.C R M).data k)) (-1)))
    (X:=Loc.H t ((Standard.C R M).A k))
    (Y:=((Standard.C R M).A k)) (K:=k)
    (fun x z => originalOddIntoLiteralH0Dual51 s x z)
    (originalOddSandwichFn51 (k:=k) (R:=R) (M:=M) a b)
    (originalLiteralCechSandwich51 (t:=t) (k:=k) (R:=R) (M:=M) a b)
    (fun y => b * (y * a))
    (fun n y => Loc.layer t ((Standard.C R M).A k) n y)
    (Loc.rep t ((Standard.C R M).A k))
    (fun n y => originalLiteralCechSandwichLayer51 (t:=t) (k:=k) (R:=R) (M:=M) a b y n)
    (fun x n y => originalLiteralH0Dual_products51 s a b y x n)

#print axioms originalLiteralCechDualSandwichLaw51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
