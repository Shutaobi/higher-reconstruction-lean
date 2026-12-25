import HigherReconstruction.PaperJoins.Sec052LiteralCechPrincipalRead
import HigherReconstruction.PaperJoins.Sec052GenericMarkFromFractions
import HigherReconstruction.PaperJoins.Sec051OriginalUnreducedCechToAlgebraicOmega

/-! Concrete marks on the chosen native Γ prefix. No independent read
equivalence or compatibility law on the new HH coefficient is supplied. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
open PrincipalExt PrincipalExt.InjectiveRead
attribute [local instance] Series.isLocal Series.isNoetherian cechKModule51
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] actualGammaCoeffKModule51
universe u
variable {k R M : Type u} [iK : Field k] [iR : CommRing R] [ikR : Algebra k R]
    [iLocal : IsLocalRing R] [iNoeth : IsNoetherianRing R] [iM : AddCommGroup M]
    [iRM : Module R M] [iFin : Module.Finite R M] [ikM : Module k M]
    [itower : IsScalarTower k R M]
variable {P : Pack k ((Standard.C R M).A k)}


variable (l : Lift (Standard.actual (T:=R) (M:=M) k) P.chart)


set_option maxRecDepth 6500 in
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalCechOddPrincipalMark52
    (s : OriginalMCMCoefficientStatement51 k R M P l.t) :=
  let c := originalStableToH0Cech51 (R:=R) (M:=M) k l.t
  let p := unreducedCechToPrincipal51 (Standard.actual (T:=R) (M:=M) k) P.chart l
  let b := Standard.actual (T:=R) (M:=M) k
  let old := originalOddIntoLiteralH0Dual51 s
  let layer := fun nv : ℕ × Stable R M => Loc.layer l.t (Stable R M) nv.1 nv.2
  let slot := fun nv : ℕ × Stable R M => Parameter.slot (k:=k) nv.1 (P.chart.q (b nv.2))
  let covering : Function.Surjective layer := fun z => by
    obtain ⟨n,v,h⟩ := Loc.rep l.t (Stable R M) z
    exact ⟨(n,v),h⟩
  let oldMark := fun (y : COS.H (full ((Standard.C R M).data k)) (-1)) (nv : ℕ × Stable R M) =>
    (congrArg (old y) (originalStableToH0Cech_layer51 (R:=R) (M:=M) k l.t nv.1 nv.2)).trans
      (originalLiteralH0Dual_mark51 s y nv.1 (b nv.2))
  let principalMark := fun nv : ℕ × Stable R M =>
    unreducedCechToPrincipal_fraction51 b P.chart l nv.1 nv.2
  allReadFromFractions52 c.toEquiv p (fun y z => old y z) s.geometric.e
    (fun y z => Omega.unwrap y z) layer slot covering oldMark principalMark

#print axioms originalCechOddPrincipalMark52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
