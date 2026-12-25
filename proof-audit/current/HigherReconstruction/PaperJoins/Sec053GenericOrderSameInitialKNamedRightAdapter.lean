import HigherReconstruction.PaperJoins.Sec085InitialKLiteralNamedRightData
import HigherReconstruction.PaperJoins.Sec053GenericNativeOriginalBoothSiteFromLiteralPsi

/-! The arbitrary original Order supplies its own nonzero stable
algebra and exact module. The generic named Keller/source data is
consumed at the single initial selected model rather than supplying
a finished Booth-site right extension. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
open Periodic.Cat Periodic.Cat.DG HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.Modifying
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

variable {k R M : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]


def nativeOriginalBoothKellerRightData53
    (A : Order k R M) (Perf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k)
    (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k)) : Type _ :=
  letI := A.active
  NativeSelectedLiteralKellerRightData85 k R M Perf frame
 
variable (A : Order k R M) (Perf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k)
variable (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))

def nativeOriginalBoothLiteralRightFromChosenKeller53
    (x : nativeOriginalBoothKellerRightData53 A Perf frame)
    {I : Type} [Fintype I] [DecidableEq I] (E : Equation k I R)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R)
    (st : NativeDepthSingletonExtendStacks090R31 (P k I))
    (pub : PublishedPhysicalDGUniversal85 k)
    (fib : NativeKellerPhysicalFibrancyRead85 k frame) :
    NativeOriginalBoothLiteralRight53 A Perf.selectInitialSourceRawFlags85 := by
  letI := A.active
  exact ⟨nativeSelectedLiteralKellerRightDataToRight85 k R M Perf frame
    x E hDr cw st pub fib⟩

#print axioms nativeOriginalBoothLiteralRightFromChosenKeller53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
