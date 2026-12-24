import HigherReconstruction.PaperJoins.Sec033ActualRelativeCollapseCorestrictAndTaylor
import HigherReconstruction.PaperJoins.Sec033ActualPrimitiveKoszulNativePeriodCompatibleFold
import HigherReconstruction.HHBarKoszulPoint
import HigherReconstruction.HHBarKoszulProduct

/-! Identify the actual folded Koszul dg algebra with the residue-fold
of the original raw suspended bar operations. This is the exact
compatibility needed for the named parity minimal comparison, not
an abstract quasi-isomorphic replacement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.KoszulModel
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.HHBarMap
open Axis Axis.Hyper Axis.Residual DiagonalEnriched DiagonalOrdinary
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
variable (b : I→MvPowerSeries I k) (d : Bool)
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

theorem nativeFoldedCoordinates_value33 (n : ℤ) (x : (model b d).c.X n) :
    (nativeFoldedCoordinates33 b d n x).val =
      relativeUnaryProjection33 d ((dg b d n).symm x).val := rfl

theorem nativeFoldedCoordinates_period33 (n : ℤ) (x : (model b d).c.X n) :
    (nativeFoldedCoordinates33 b d (n+2) (nativeDegreeTwoUp33 b d n x)).val =
      (nativeFoldedCoordinates33 b d n x).val := by
  rw [nativeFoldedCoordinates_value33,nativeFoldedCoordinates_value33]
  have e : (dg b d (n+2)).symm (nativeDegreeTwoUp33 b d n x) =
      actualTwoPeriodFibreShift33 d g n ((dg b d n).symm x) := by
    simp [nativeDegreeTwoUp33]
  rw [e]
  change forget (relativeFrameLinear33 d (shift (factor d) ((dg b d n).symm x).val)) =
    forget (relativeFrameLinear33 d ((dg b d n).symm x).val)
  rw [show factor d = factor d*1 by ring,relativeFrameLinear_period33,relativeForget_shift33]

theorem nativeFoldedCoordinates_actualUp33 (P : ActualPeriodicDG33 (model b d))
    (h : NativeActualPeriodCompatible33 b d P) (n : ℤ) (x : (model b d).c.X n) :
    (nativeFoldedCoordinates33 b d (n+2) (P.period.up n x)).val =
      (nativeFoldedCoordinates33 b d n x).val := by
  rw [(nativeActualPeriodCompatibility_iff33 b d P).mp h]
  exact nativeFoldedCoordinates_period33 b d n x

private theorem rawRelative33 : RelativePeriodArray33 (factor d) (operations b d) :=
  originalUnfolded_is_relative33 d g g 1 (raw b) (raw_grade b)

private theorem rawIntegerGrade33 (w : List (Label k I×ℤ)) (a : Label k I×ℤ)
    (ha : a∈(operations b d w).support) :
    Unfold.wt d g a=degree (Unfold.wt d g) w+1 :=
  ((raw_grade b).support d w a ha).1

theorem nativeFoldedCoordinates_diff33 (n : ℤ) (x : (model b d).c.X n) :
    (nativeFoldedCoordinates33 b d (n+1) ((model b d).c.d n x)).val =
      unary (relativeFoldArray33 d (operations b d)) (nativeFoldedCoordinates33 b d n x).val := by
  rw [nativeFoldedCoordinates_value33,nativeFoldedCoordinates_value33,d_symm]
  exact relativeUnaryProjection_comm33 d g g 1 (operations b d) (rawRelative33 b d)
    (rawIntegerGrade33 b d) ((dg b d n).symm x).val

theorem nativeFoldedCoordinates_mul33 {p q n : ℤ} (e : p+q=n)
    (x : (model b d).c.X p) (y : (model b d).c.X q) :
    (nativeFoldedCoordinates33 b d n (koszulSign k (p-1) • (model b d).m e x y)).val =
      HigherReconstruction.BarVariation.taylor (relativeFoldArray33 d (operations b d))
        (HigherReconstruction.BarTriangular.letter (nativeFoldedCoordinates33 b d p x).val * HigherReconstruction.BarTriangular.letter (nativeFoldedCoordinates33 b d q y).val) := by
  rw [nativeFoldedCoordinates_value33,mul_symm]
  rw [relativeCollapse_taylor33 d g g 1 (operations b d) (rawRelative33 b d) (rawIntegerGrade33 b d)]
  rw [relativeWordCollapse_mul33,relativeWordCollapse_letter33,relativeWordCollapse_letter33,
    nativeFoldedCoordinates_value33,nativeFoldedCoordinates_value33]
  rfl

theorem nativeFoldedDiff_sameRaw33 (P : ActualPeriodicDG33 (model b d))
    (h : NativeActualPeriodCompatible33 b d P) (a : Bool)
    (x : (model b d).c.X (foldDegree33 a)) :
    (nativeFoldedCoordinates33 b d (foldDegree33 (!a)) (actualFoldDiff33 P a x)).val =
      unary (relativeFoldArray33 d (operations b d))
        (nativeFoldedCoordinates33 b d (foldDegree33 a) x).val := by
  cases a
  · exact nativeFoldedCoordinates_diff33 b d 0 x
  · change (nativeFoldedCoordinates33 b d 0 ((P.period.up 0).symm ((model b d).c.d 1 x))).val =
      unary (relativeFoldArray33 d (operations b d)) (nativeFoldedCoordinates33 b d 1 x).val
    have e := nativeFoldedCoordinates_actualUp33 b d P h 0 ((P.period.up 0).symm ((model b d).c.d 1 x))
    rw [LinearEquiv.apply_symm_apply] at e
    rw [←e]
    exact nativeFoldedCoordinates_diff33 b d 1 x

theorem nativeFoldedMul_sameRaw33 (P : ActualPeriodicDG33 (model b d))
    (h : NativeActualPeriodCompatible33 b d P) (a c : Bool)
    (x : (model b d).c.X (foldDegree33 a)) (y : (model b d).c.X (foldDegree33 c)) :
    (nativeFoldedCoordinates33 b d (foldDegree33 (foldParitySum33 a c))
      (koszulSign k (foldDegree33 a-1) • actualFoldMul33 P a c x y)).val =
      HigherReconstruction.BarVariation.taylor (relativeFoldArray33 d (operations b d))
        (HigherReconstruction.BarTriangular.letter (nativeFoldedCoordinates33 b d (foldDegree33 a) x).val *
          HigherReconstruction.BarTriangular.letter (nativeFoldedCoordinates33 b d (foldDegree33 c) y).val) := by
  cases a <;> cases c
  · exact nativeFoldedCoordinates_mul33 b d (rfl : (0:ℤ)+0=0) x y
  · exact nativeFoldedCoordinates_mul33 b d (rfl : (0:ℤ)+1=1) x y
  · exact nativeFoldedCoordinates_mul33 b d (rfl : (1:ℤ)+0=1) x y
  · change (nativeFoldedCoordinates33 b d 0 (koszulSign k (1-1:ℤ) •
        (P.period.up 0).symm ((model b d).m (rfl:(1:ℤ)+1=2) x y))).val = _
    rw [←map_smul]
    have e := nativeFoldedCoordinates_actualUp33 b d P h 0
      ((P.period.up 0).symm (koszulSign k (1-1:ℤ) • (model b d).m (rfl:(1:ℤ)+1=2) x y))
    rw [LinearEquiv.apply_symm_apply] at e
    rw [←e]
    exact nativeFoldedCoordinates_mul33 b d (rfl : (1:ℤ)+1=2) x y

#print axioms nativeFoldedCoordinates_actualUp33
#print axioms nativeFoldedCoordinates_diff33
#print axioms nativeFoldedCoordinates_mul33
#print axioms nativeFoldedDiff_sameRaw33
#print axioms nativeFoldedMul_sameRaw33
end HigherReconstruction.Characteristic.K.HExt.KoszulModel
