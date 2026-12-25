import HigherReconstruction.PaperJoins.Sec052NativeHHPointSquare
import HigherReconstruction.PaperJoins.Sec052NativeStablePrincipalRead
import HigherReconstruction.PaperJoins.Sec052GenericSameLiteralCechPhiRead
import HigherReconstruction.PaperJoins.Sec052NativeGammaPrincipalRead
import HigherReconstruction.PaperJoins.Sec052CechOddPrincipalMark
import HigherReconstruction.PaperJoins.Sec052NativeMCMLiteralChartLift
import HigherReconstruction.PaperJoins.Sec051OriginalIntrinsicGammaPhiNativeRealization
import HigherReconstruction.PeifferOrbitReindex

/-! The actual native full-dual word map uses the same physical φ of
Section 5.1. Recover its original stable-chart donor from each literal
chart; compare the principal reads on actual fractions before passing to Γ. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open CechSupport CechSupport.Lift.OriginalReductionPC
open PrincipalExt PrincipalExt.InjectiveRead
attribute [local instance] Series.isLocal Series.isNoetherian cechKModule51
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] actualGammaCoeffKModule51
universe u

section Pair
variable {k R S M N : Type u} [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Module k N] [IsScalarTower k S N]
    {P : Pack k ((Standard.C R M).A k)} {Q : Pack k ((Standard.C S N).A k)}
    (l : Lift (Standard.actual (T:=R) (M:=M) k) P.chart)
    (r : Lift (Standard.actual (T:=S) (M:=N) k) Q.chart)
    (φ : (Standard.C R M).A k ≃ₐ[k] (Standard.C S N).A k)


set_option maxRecDepth 6500 in
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
def originalLiteralNativeChartLoc52 :=
  let c := originalStableToH0Cech51 (R:=R) (M:=M) k l.t
  let d := originalStableToH0Cech51 (R:=S) (M:=N) k r.t
  let p := unreducedCechToPrincipal51 (Standard.actual (T:=R) (M:=M) k) P.chart l
  let q := unreducedCechToPrincipal51 (Standard.actual (T:=S) (M:=N) k) Q.chart r
  let F := nativeStableChart52 (P:=P)
  let G := nativeStableChart52 (P:=Q)
  let a := Standard.actual (T:=R) (M:=M) k
  let b := Standard.actual (T:=S) (M:=N) k
  let θ := (a.trans φ).trans b.symm
  let p₀ := unreducedCechToPrincipal51 AlgEquiv.refl F (nativeStableChartLift52 l)
  let q₀ := unreducedCechToPrincipal51 AlgEquiv.refl G (nativeStableChartLift52 r)
  sameLiteralCechPhiRead52 c.toEquiv d.toEquiv p.toEquiv p₀.toEquiv q.toEquiv q₀.toEquiv
    (P.chart.intrinsic Q.chart φ).loc.toEquiv (F.intrinsic G θ).loc.toEquiv
    (nativeStablePrincipalRead52 l) (nativeStablePrincipalRead52 r)
    (ResidueDual.Parameter.nativeMarkedLocSame52 F G P.chart Q.chart a b φ
      (nativeStableChartMark52 (P:=P)) (nativeStableChartMark52 (P:=Q)))

end Pair
#print axioms originalLiteralNativeChartLoc52
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
