import HigherReconstruction.PaperJoins.Sec052NativeGammaPhiDefinition
import HigherReconstruction.PaperJoins.Sec052GenericNativePhiReadFromCech
import HigherReconstruction.PaperJoins.Sec052AbstractThreeTransportNoGeometricWhnf
import HigherReconstruction.PaperJoins.Sec052OriginalFirstSectionsAtOwnMCM

/-! The coefficient map is the actual canonical Γ map induced by the
given ordinary algebra isomorphism; the word formula is verified before
taking HH. The last theorem consumes the exact original two MCM first
section theorem, not an NCCR/full extension. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
open PrincipalExt PrincipalExt.InjectiveRead
attribute [local instance] Series.isLocal Series.isNoetherian cechKModule51
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] actualGammaCoeffKModule51
universe u
variable {k R S M N : Type u} [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Module k N] [IsScalarTower k S N]
    {P : Pack k ((Standard.C R M).A k)} {Q : Pack k ((Standard.C S N).A k)}
    (l : Lift (Standard.actual (T:=R) (M:=M) k) P.chart)
    (r : Lift (Standard.actual (T:=S) (M:=N) k) Q.chart)
    (φ : (Standard.C R M).A k ≃ₐ[k] (Standard.C S N).A k)
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000


set_option maxHeartbeats 1400000 in
def originalNativeGammaPhiRead52 :=
  let rd := originalNativeGammaCechRead52 (k:=k) (R:=R) (M:=M) l.t
  let sd := originalNativeGammaCechRead52 (k:=k) (R:=S) (M:=N) r.t
  let p := originalLiteralCechPrincipalRead52 l
  let q := originalLiteralCechPrincipalRead52 r
  let e := originalLiteralCechPhi51 (nativeStableChart52 (P:=P)) (nativeStableChart52 (P:=Q))
    (nativeStableChartLift52 l) (nativeStableChartLift52 r) φ
  nativePhiReadFromCechRead52 rd.toEquiv sd.toEquiv e.toEquiv p.toEquiv q.toEquiv
    (P.chart.intrinsic Q.chart φ).loc.toEquiv
    (originalLiteralNativeChartLoc52 l r φ)

#print axioms originalNativeGammaPhiRead52
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
