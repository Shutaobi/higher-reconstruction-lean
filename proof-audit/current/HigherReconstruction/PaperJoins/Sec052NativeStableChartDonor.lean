import HigherReconstruction.PaperJoins.Sec052NativeHHPointSquare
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

/-- The stable chart is not assumed to exist separately; reindex the same
literal quotient by the original stable-to-H0 comparison. -/
def nativeStableChart52 :
    Parameter k (Stable R M) P.R :=
  P.chart.reindex (Standard.actual (T:=R) (M:=M) k).symm

omit [IsLocalRing R] in
theorem nativeStableChartMark52 (v : Stable R M) :
    P.chart.q (Standard.actual (T:=R) (M:=M) k v) = (nativeStableChart52 (P:=P)).q v := by
  rfl

/-- Keep the very same denominator and its membership witness. -/
def nativeStableChartLift52 :
    Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) (nativeStableChart52 (P:=P)) :=
  ⟨l.t,l.mem,l.marked⟩

end One
#print axioms nativeStableChartMark52
#print axioms nativeStableChartLift52
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
