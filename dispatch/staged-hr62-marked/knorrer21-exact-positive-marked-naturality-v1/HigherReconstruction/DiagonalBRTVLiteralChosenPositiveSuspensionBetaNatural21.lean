import HigherReconstruction.DiagonalBRTVActualFrobeniusChosenSuspensionStable31
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiSameCoker21
import HigherReconstruction.DiagonalBRTVLiteralClosedOddShiftInclNatural21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftQuotientNatural21

/-! Naturality on the actual original Coker labels of the comparison
from a chosen positive Frobenius suspension to the signed literal
one. The two composites lift the very same ordinary Coker arrow into
the actual literal target free row. The signed odd and quotient
naturality are the checked literal ones, not new choices of sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

universe u
private abbrev literalMarkedPositiveNaturalityTable21 {k I : Type u} [Field k] (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg

variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalChosenPositiveSuspensionBeta_naturalOnClosed21
    (aAff : Affine F) {d : ℕ} (hBase : Depth.AtLeast R R d)
    (a : (literalMarkedPositiveNaturalityTable21 F).ZMap Q T 0)
    (E : ActualFrobeniusProjectiveRow31 (literalEntryCokerStableCMObject21 k s aAff d hBase Q))
    (H : ActualFrobeniusProjectiveRow31 (literalEntryCokerStableCMObject21 k s aAff d hBase T))
    (u : E.J.val.M →ₗ[R] H.J.val.M) (v : E.S.val.M →ₗ[R] H.S.val.M)
    (hu : ∀ x, u (E.row.i x) = H.row.i (s.onLiteralClosedCoker31 a x))
    (hv : ∀ y, v (E.row.p y) = H.row.p (u y))
    (vQ : E.J.val.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (vT : H.J.val.M →ₗ[R] (s.literalShiftFreeCoh31 T.down).M)
    (βQ : E.S.val.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (βT : H.S.val.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 T.down)).M)
    (hjQ : ∀ x, vQ (E.row.i x) = literalShiftInclR31 s Q.down x)
    (hjT : ∀ x, vT (H.row.i x) = literalShiftInclR31 s T.down x)
    (hqQ : ∀ y, βQ (E.row.p y) = literalSignedShiftQuotientR21 s Q.down (vQ y))
    (hqT : ∀ y, βT (H.row.p y) = literalSignedShiftQuotientR21 s T.down (vT y)) :
    let N := nulls R E.S.val.M (s.entryCok (Factor.literalSuspendFactor31 T.down)).M
    N.mkQ (βT.comp v) =
      N.mkQ ((s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 (algebraMap k (P k I)) a)).comp βQ) := by
  let B := literalEntryCokerStableCMObject21 k s aAff d hBase T
  let L : ActualFrobeniusProjectiveRow31 B :=
    actualFrobeniusProjectiveRowOfCoker31 s aAff d hBase B T
      (LinearEquiv.refl R (s.entryCok T.down).M)
  have hL : L.row.i = literalShiftInclR31 s T.down ∧
      L.row.p = literalSignedShiftQuotientR21 s T.down :=
    actualFrobeniusProjectiveRow_originalArrows31 s aAff d hBase T
  let f : (s.entryCok Q.down).M →ₗ[R] B.val.M := s.onLiteralClosedCoker31 a
  let o : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] L.J.val.M :=
    literalClosedOddFreeShiftMapR21 s a
  let fS : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] L.S.val.M :=
    s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 (algebraMap k (P k I)) a)
  let u₁ : E.J.val.M →ₗ[R] L.J.val.M := vT.comp u
  let u₂ : E.J.val.M →ₗ[R] L.J.val.M := o.comp vQ
  let w₁ : E.S.val.M →ₗ[R] L.S.val.M := βT.comp v
  let w₂ : E.S.val.M →ₗ[R] L.S.val.M := fS.comp βQ
  have hi₁ (x : (s.entryCok Q.down).M) : u₁ (E.row.i x) = L.row.i (f x) := by
    calc
      _ = vT (H.row.i (f x)) := congrArg (fun z : H.J.val.M => vT z) (hu x)
      _ = literalShiftInclR31 s T.down (f x) := hjT (f x)
      _ = _ := (LinearMap.congr_fun hL.1 (f x)).symm
  have hi₂ (x : (s.entryCok Q.down).M) : u₂ (E.row.i x) = L.row.i (f x) := by
    calc
      _ = o (literalShiftInclR31 s Q.down x) :=
        congrArg (fun z : (s.literalShiftFreeCoh31 Q.down).M => o z) (hjQ x)
      _ = literalShiftInclR31 s T.down (f x) := literalSignedShiftIncl_closedOddMap_natural21 s a x
      _ = _ := (LinearMap.congr_fun hL.1 (f x)).symm
  have hp₁ (y : E.J.val.M) : w₁ (E.row.p y) = L.row.p (u₁ y) := by
    calc
      _ = βT (H.row.p (u y)) := congrArg (fun z : H.S.val.M => βT z) (hv y)
      _ = literalSignedShiftQuotientR21 s T.down (vT (u y)) := hqT (u y)
      _ = _ := (LinearMap.congr_fun hL.2 (u₁ y)).symm
  have hp₂ (y : E.J.val.M) : w₂ (E.row.p y) = L.row.p (u₂ y) := by
    calc
      _ = fS (literalSignedShiftQuotientR21 s Q.down (vQ y)) :=
        congrArg (fun z : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M => fS z) (hqQ y)
      _ = literalSignedShiftQuotientR21 s T.down (u₂ y) :=
        (literalSignedShiftQuotient_closedOddMap_natural21 s a (vQ y)).symm
      _ = _ := (LinearMap.congr_fun hL.2 (u₂ y)).symm
  exact actualFrobeniusChosenSuspension_classEq31 E L f f u₁ u₂ w₁ w₂
    hi₁ hi₂ hp₁ hp₂ rfl

#print axioms literalChosenPositiveSuspensionBeta_naturalOnClosed21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
