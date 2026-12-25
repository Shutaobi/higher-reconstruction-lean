import HigherReconstruction.PaperJoins.Sec085GenericInitialKActualLiteralRightInput
import HigherReconstruction.PaperJoins.Sec085SelectedKellerSourceUsesOnlyTheMarkedNativeInclusion
import HigherReconstruction.PaperJoins.Sec085SelectedLiteralKellerQuotientModel
import HigherReconstruction.PaperJoins.Sec085ActualOriginalBoothComparisonInNativeWord

/-!
One chosen native marked Morita inclusion j and its actual trivial
cofibration in the common F. The uniform named native Morita criterion
gives the quasi-full-faithful regular edge and finite marked generation
on that very same native source; the genuine old source read proves the
old generator. No separate old generator or independent end edge is an
input. The actual q/ι world choices give their exact coordinate reads,
and the actual literal comparison B is constructed on the original
column. The named nonpositive premise concerns only that exact B.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory HHPrimitive HHPrimitive.COS HHBarMap.DGSide Periodic
open Periodic.Cat Periodic.Cat.DG
open FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
open TableHomLift31 (liftTable_pretriangulated31 liftTableHZeroEquivalence31)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
variable (k R M : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M] [Nontrivial ((C R M).A k)]
variable (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k)
variable (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))

structure NativeSelectedLiteralKellerRightData85 where
  selectedQuotient : NativeChosenLiteralKellerQuotientModel85 K (actualKellerOriginalSourceDG85 k R M)
  j : nativeOriginalLiftedSingleton85 (actualKellerOriginalSourceDG85 k R M) ⟶
    nativeOriginalLiftedWorld85 (K.perf (actualKellerOriginalSourceDG85 k R M))
  cof : F.trivialCof j
  criterion : GenuineNativeMoritaMarkedGeneratorCriterion85 F
  nonpositive : NativeActualLiteralBoothWordNonpositive85 k R M
    (actualOriginalBoothLiteralWordComparison85 k R M)

def nativeSelectedLiteralKellerRightDataToRight85
    (x : NativeSelectedLiteralKellerRightData85 k R M K F)
    {I : Type} [Fintype I] [DecidableEq I] (E : Equation k I R)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R)
    (st : NativeDepthSingletonExtendStacks090R31 (P k I))
    (pub : PublishedPhysicalDGUniversal85 k)
    (fib : NativeKellerPhysicalFibrancyRead85 k F) :
    ActualNativeBoothLiteralRightInput85 k R M K.selectInitialSourceRawFlags85 :=
  let rd := x.selectedQuotient.toRead
  let a := actualSelectedKellerSourceFromOneNativeMoritaInclusion85
    F K (actualKellerOriginalSourceDG85 k R M) rd x.criterion x.j x.cof
  let B := actualOriginalBoothLiteralWordComparison85 k R M
  actualNativeLiteralRightInputFromChosenInitialKeller85 k R M K E hDr cw st
    F a B x.nonpositive rd pub fib

#print axioms nativeSelectedLiteralKellerRightDataToRight85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
