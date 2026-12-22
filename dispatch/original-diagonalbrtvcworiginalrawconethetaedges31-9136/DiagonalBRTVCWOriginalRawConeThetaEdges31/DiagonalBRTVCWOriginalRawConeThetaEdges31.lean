import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVNativeWordRawChainCone31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The two actual cone/shift representatives on the strict canonical
CW arrow of the same original fibre. The degree-zero chain projection
and the degree-one shift identification are read in the small actual
singular Yoneda Hom, not replaced by an ordinary abstract map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open BoundedSingularHom (j)
open BoundedTheta (thetaHomogeneous)
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type v} [Fintype I] [IsLocalRing R] {f : P k I}
variable (s : Fibre k R f) (hCW : CW93PublishedFiniteStatement31 k R)

local notation "KP" => nativePerfectK31 R
local notation "CWa" => nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW
local notation "CWf" => actualCW73FirstDerivedHomInvariant31 (R:=R) k

private theorem actualCWChosenZeroWordThetaRead31 {X Y : BoundedCoh R} (n : ℤ)
    (z : Homogeneous X Y n) :
    (((CWa).f X Y).app n (zeroWord k KP z)).down =
      j k X Y n 0 (thetaHomogeneous k n z) := by
  change actualSYWordEval31 k CWf X Y n (zeroWord k KP z) = _
  exact (actualSYWordEval_zero31 k CWf n z).trans (actualSYThetaOnZero_apply31 k KP X Y n z)

theorem actualCWChosenRawConeProjectionThetaRead31 {A B : BoundedCoh R} (g : A ⟶ B) :
    let X := chainCone31 g
    let Y := nativeShift31 A 1
    let p := actualNativeChainConeSourceProjection31 g
    (((CWa).f X Y).app 0 (nativeWordChainCycle31 k KP p).val).down =
      j k X Y 0 0 (thetaHomogeneous k 0 (ofChain (A:=X) (B:=Y) p).val) := by
  simpa only [nativeWordChainCycle_val31] using
    (actualCWChosenZeroWordThetaRead31 k s hCW 0
      (ofChain (A:=chainCone31 g) (B:=nativeShift31 A 1)
        (actualNativeChainConeSourceProjection31 g)).val)

theorem actualCWChosenRawConeShiftOutThetaRead31 (A : BoundedCoh R) :
    (((CWa).f (nativeShift31 A 1) A).app 1
      (zeroWord k KP (nativeShiftOut31 A 1))).down =
      j k (nativeShift31 A 1) A 1 0 (thetaHomogeneous k 1 (nativeShiftOut31 A 1)) :=
  actualCWChosenZeroWordThetaRead31 k s hCW 1 (nativeShiftOut31 A 1)

#print axioms actualCWChosenRawConeProjectionThetaRead31
#print axioms actualCWChosenRawConeShiftOutThetaRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
