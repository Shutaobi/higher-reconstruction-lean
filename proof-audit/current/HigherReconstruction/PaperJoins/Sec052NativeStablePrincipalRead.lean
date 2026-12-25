import HigherReconstruction.PaperJoins.Sec052NativeStableChartDonor
import HigherReconstruction.PaperJoins.Sec052GenericSameReadFromFractions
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

section One
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M]
variable {P : Pack k ((Standard.C R M).A k)}
variable (l : Lift (Standard.actual (T:=R) (M:=M) k) P.chart)


set_option maxRecDepth 6000 in
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 140000 in
def nativeStablePrincipalRead52 :=
  let b := Standard.actual (T:=R) (M:=M) k
  let p := unreducedCechToPrincipal51 b P.chart l
  let q := unreducedCechToPrincipal51 AlgEquiv.refl (nativeStableChart52 (P:=P))
    (nativeStableChartLift52 l)
  let layer := fun nv : ℕ × Stable R M => Loc.layer l.t (Stable R M) nv.1 nv.2
  let slot := fun nv : ℕ × Stable R M => Parameter.slot (k:=k) nv.1 (P.chart.q (b nv.2))
  let cover : Function.Surjective layer := fun z => by
    obtain ⟨n,v,h⟩ := Loc.rep l.t (Stable R M) z
    exact ⟨(n,v),h⟩
  let hp := fun nv : ℕ × Stable R M =>
    unreducedCechToPrincipal_fraction51 b P.chart l nv.1 nv.2
  let hq := fun nv : ℕ × Stable R M =>
    (unreducedCechToPrincipal_fraction51 AlgEquiv.refl (nativeStableChart52 (P:=P))
        (nativeStableChartLift52 l) nv.1 nv.2).trans
      (congrArg (Parameter.slot (k:=k) nv.1) (nativeStableChartMark52 (P:=P) nv.2).symm)
  sameReadFromFractions52 layer p q slot cover hp hq
end One
#print axioms nativeStablePrincipalRead52
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
