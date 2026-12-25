import HigherReconstruction.PaperJoins.Sec085RegularKellerBundleBeforeSpecializingFiniteModuleSY
import HigherReconstruction.PaperJoins.Sec085NativeActualBoothPerfectExtensionAtLiteralWord

/-! The marker is exactly the original left column over the
chosen Q, and the old strict map is built from its actual native
dg lift. There is no arbitrary readMap, inverse coordinate choice
on all outgoing maps, or extra assertion on Λ coefficients. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive HHPrimitive.COS HHBarMap.DGSide Periodic
open Periodic.Cat Periodic.Cat.DG
open FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1700000
variable (k R M : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M] [Nontrivial ((C R M).A k)]
variable (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k)
local notation "Dfull" => actualKellerOriginalSourceDG85 k R M
local notation "SΓ" => actualOriginalSYChosenFiniteModuleQuotient85 k R

/-- Same original subtype and same B.transported, with the generic record
first constructed before unfolding the physical SY chart. -/
def actualRegularBoothAtLiteralWordFromNativeRLP85
    (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
    (a : ChosenPhysicalKellerRegularSource85 F K Dfull)
    (B : NativeLiteralWordBoothComparison85 k R M)
    (fib : F.MoritaFibrant (nativeOriginalLiftedWorld85 (SΓ).Y)) :
    nativeRLPExactRegularRead85 k R M SΓ K.selectInitialSourceRawFlags85 B.transported := by
  have read : _root_.HigherReconstruction.Periodic.Cat.DG.GenuineOldPeriodicDGRead85 (SΓ).Y.B :=
    actualNativeOldWorldHasGenuinePeriodicRead85 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  exact actualChosenKellerRegularBundleForGivenFiniteModuleSY85 k R M K SΓ F a B.transported fib read

#print axioms actualRegularBoothAtLiteralWordFromNativeRLP85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
