import HigherReconstruction.PaperJoins.Sec085Keller410MarkedStrictFunctorAtSpecifiedAction
import HigherReconstruction.PaperJoins.Sec085ActualSourcePerfectShiftsFromConesAndDesuspension
import HigherReconstruction.PaperJoins.Sec085NativeActualBoothPerfectExtensionAtLiteralWord

/- Use exactly the strict transported original literal Word comparison.
In the second declaration Booth's original nonpositive hypothesis is for
this same B. Neither declaration imports a normalized h-action proof. -/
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
set_option maxRecDepth 17000
set_option maxHeartbeats 2200000
universe w j
variable (k R M : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M] [Nontrivial ((C R M).A k)]
variable (Perf : Periodic.Cat.Perfect.{0,1} k)
local notation "Dfull" => actualKellerOriginalSourceDG85 k R M
local notation "SΓ" => actualOriginalSYChosenFiniteModuleQuotient85 k R
local notation "Qcol" => actualKellerOriginalRegularColumn85 k R M
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
def nativeBoothLiteralWordExtensionFromKeller410KY438_85
    {I : Type} [Fintype I] [DecidableEq I] (E : Equation k I R)
  (cw : CW93PublishedFiniteStatement31 k R) (ky : BoothKY438OnOrdinaryFormalHypersurface85 k R)
  (pre : (S₀).model.dg.Pretriangulated)
  {V : Type w} [CategoryTheory.Category.{j} V] {F : KellerTabuada410ModelFrame85 V}
  (a : GenuineKellerRightSource85 F Perf Dfull)
  (b : GenuineKellerRightTarget85 a (SΓ).Y)
  (descent : Descends (Perf.perf Dfull).B (Perf.model Dfull).W
    (Perf.model Dfull).q (Perf.perf Dfull).G.Intrinsic
    ((SΓ).Y.B.full ((SΓ).Y.G.thickOf Qcol)))
  (ext : ExtendsTo (Perf.model Dfull).W (Perf.model Dfull).Z.B
    (Perf.model Dfull).ι ((SΓ).Y.B.full ((SΓ).Y.G.thickOf Qcol)))
    (B : NativeLiteralWordBoothComparison85 k R M) :
    NativeActualBoothPerfectExtensionAtLiteralWord85 k R M Perf B := by
  let u := actualBoothRegularFunctorAtSpecifiedActionViaKeller410_85
    (V:=V) (F:=F) k R M Perf E cw ky pre a b B.transported
  refine ⟨u.val,u.property.2,actualAllRightPerfectShiftsFromConesAndDesuspension85
      (Perf.perf Dfull).G (Perf.model Dfull).cones a.desuspension,?_,?_⟩
  · change Descends (Perf.perf Dfull).B (Perf.model Dfull).W
      (Perf.model Dfull).q (Perf.perf Dfull).G.Intrinsic
      ((SΓ).Y.B.full ((SΓ).Y.G.thickOf (u.val.f u.val.Q)))
    rw [u.property.1]
    exact descent
  · change ExtendsTo (Perf.model Dfull).W (Perf.model Dfull).Z.B
      (Perf.model Dfull).ι ((SΓ).Y.B.full ((SΓ).Y.G.thickOf (u.val.f u.val.Q)))
    rw [u.property.1]
    exact ext

def actualNativeBoothLiteralRightFromKeller410KY438_85
    {I : Type} [Fintype I] [DecidableEq I] (E : Equation k I R)
  (cw : CW93PublishedFiniteStatement31 k R) (ky : BoothKY438OnOrdinaryFormalHypersurface85 k R)
  (pre : (S₀).model.dg.Pretriangulated)
  {V : Type w} [CategoryTheory.Category.{j} V] {F : KellerTabuada410ModelFrame85 V}
  (a : GenuineKellerRightSource85 F Perf Dfull)
  (b : GenuineKellerRightTarget85 a (SΓ).Y)
  (descent : Descends (Perf.perf Dfull).B (Perf.model Dfull).W
    (Perf.model Dfull).q (Perf.perf Dfull).G.Intrinsic
    ((SΓ).Y.B.full ((SΓ).Y.G.thickOf Qcol)))
  (ext : ExtendsTo (Perf.model Dfull).W (Perf.model Dfull).Z.B
    (Perf.model Dfull).ι ((SΓ).Y.B.full ((SΓ).Y.G.thickOf Qcol)))
    (B : NativeLiteralWordBoothComparison85 k R M)
    (nonpos : NativeActualLiteralBoothWordNonpositive85 k R M B) :
    ActualNativeBoothLiteralRightInput85 k R M Perf :=
  ⟨B,nativeBoothLiteralWordExtensionFromKeller410KY438_85
     (V:=V) (F:=F) k R M Perf E cw ky pre a b descent ext B,nonpos⟩

#print axioms nativeBoothLiteralWordExtensionFromKeller410KY438_85
#print axioms actualNativeBoothLiteralRightFromKeller410KY438_85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
