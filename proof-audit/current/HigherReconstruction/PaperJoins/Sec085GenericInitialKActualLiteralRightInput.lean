import HigherReconstruction.PaperJoins.Sec085ActualRegularBoothAtLiteralWordFromNativeRLP
import HigherReconstruction.PaperJoins.Sec085SameLiteralExtensionFromRecognizedSelectedSource
import HigherReconstruction.PaperJoins.Sec085SelectedPerfectSourceReadTransportInitialRawFlags
import HigherReconstruction.PaperJoins.Sec085ActualOriginalSYAmbientAndFullThickPreKar
import HigherReconstruction.PaperJoins.Sec085OriginalOldSourceShiftsFromPretriangulation
import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31

/-! A single same initial K and same literal B produce the original
right input, rather than supplying a lower model. The model frame F
and its genuine regular source choice a are explicit. The only
Keller fibrancy law used is the genuine uniform physical pre/Kar
recognition, not a separately chosen strict readMap or target lift.
The source's original q/W/Z/ι and physical coordinate reads are
retained by the initial raw display selection; its target-specific
descent/extension and full thick pre/Kar are derived independently.
This producer is independent of A.active and can serve both §5.3
and the original geometric W/Hc callers. -/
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

/-- The only ordinary model-theoretic fibrancy assertion used here:
Keller4.10 applied uniformly to a nonempty actual native dg table,
with the genuine pre-triangulation and original H⁰ splittings.
No regular marked lift or desired reconstruction conclusion. -/
def NativeKellerPhysicalFibrancyRead85
    (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k)) : Prop :=
  ∀ Y : NativeLargeDGCat85 k, Nonempty Y.Obj → Y.dg.Pretriangulated →
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 Y.dg) → F.MoritaFibrant Y

variable {I : Type} [Fintype I] [DecidableEq I]

def actualNativeLiteralRightInputFromChosenInitialKeller85
    (E : Equation k I R)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R)
    (st : NativeDepthSingletonExtendStacks090R31 (P k I))
    (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
    (a : ChosenPhysicalKellerRegularSource85 F K (actualKellerOriginalSourceDG85 k R M))
    (B : NativeLiteralWordBoothComparison85 k R M)
    (h : NativeActualLiteralBoothWordNonpositive85 k R M B)
    (reads : NativeKellerSelectedQuotientRead85 K (actualKellerOriginalSourceDG85 k R M))
    (pub : PublishedPhysicalDGUniversal85 k)
    (fibrancy : NativeKellerPhysicalFibrancyRead85 k F) :
    ActualNativeBoothLiteralRightInput85 k R M (K.selectInitialSourceRawFlags85) := by
  have H := actualOriginalSYOldAmbientPreKar85 E hDr cw st
  have fib : F.MoritaFibrant (nativeOriginalLiftedWorld85 ((actualOriginalSYChosenFiniteModuleQuotient85 k R)).Y) :=
    fibrancy _ ⟨(actualKellerOriginalRegularColumn85 k R M)⟩ (liftTable_pretriangulated31 H.1)
      (actualOriginalKaroubiAfterEquivalence85
        (liftTableHZeroEquivalence31 ((actualOriginalSYChosenFiniteModuleQuotient85 k R)).Y.B.chain.table) H.2)
  let a₀ := actualRegularBoothAtLiteralWordFromNativeRLP85 k R M K F a B fib
  let u := a₀.val
  let rd := reads.selectInitialRawFlags85
  have sh := actualChosenSourceHasAllShiftsFromNativePre85 (((K.selectInitialSourceRawFlags85)).perf (actualKellerOriginalSourceDG85 k R M)).B rd.sourcePre
  have Ht := actualOriginalSYOldFullThickTargetPreKar85 E hDr cw st (u.f u.Q)
  let x := actualNativeLiteralRightExtensionFromRecognizedSelectedSource85
    k R M (K.selectInitialSourceRawFlags85) B u rd hDr pub a₀.property.2 sh Ht.1 Ht.2
  exact ⟨B,x,h⟩

#print axioms actualNativeLiteralRightInputFromChosenInitialKeller85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
