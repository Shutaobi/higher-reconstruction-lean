import HigherReconstruction.PaperJoins.Sec033ActualRelativeHomogeneousFibrePeriodShift
import HigherReconstruction.PaperJoins.Sec033ActualStrictPeriodDGZigzagFoldsSameParityMaps
import HigherReconstruction.HHBarKoszulNative
import HigherReconstruction.HHBarKoszulSlice

/-! The actual primitive Koszul model's degree-two shift is not merely
a marking on cohomology: under native operator evaluation it is
multiplication by the literal uPow 1 on each of the two Clifford
operator components. The folded parity coordinate equivalence keeps
the true q residue and identifies the actual degree-zero/one rows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.KoszulModel
open HigherReconstruction.Characteristic.K
open HigherReconstruction.DiagonalWeights
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.BarTriangular
open Axis Axis.Residual Axis.Hyper DiagonalEnriched DiagonalOrdinary
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
variable (b : I → MvPowerSeries I k) (d : Bool)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

/-- Same actual degree n of model b d, expressed in the relative parity
base labels. In odd mode two q residues are kept. -/
def nativeFoldedCoordinates33 (n : ℤ) :
    (model b d).c.X n ≃ₗ[k]
      Bucket k false (relativeBaseGrade33 d (g (k:=k) (I:=I))) (n-1) :=
  (dg b d n).symm.trans ((relativeFrameFiberEquiv33 d g (n-1)).trans
    (fiberEquiv k false (relativeBaseGrade33 d (g (k:=k) (I:=I))) (n-1)))

def nativeDegreeTwoUp33 (n : ℤ) : (model b d).c.X n ≃ₗ[k] (model b d).c.X (n+2) :=
  (dg b d n).symm.trans ((actualTwoPeriodFibreShift33 d g n).trans (dg b d (n+2)))

/-- Every actual homogeneous coordinate, including negative Laurent
powers, receives the literal multiplication by u on both components
of the existing flat Koszul operator model. -/
theorem nativeDegreeTwoUp_flat33 (n : ℤ) (x : (model b d).c.X n) :
    flat b d (n+2) (nativeDegreeTwoUp33 b d n x) =
      (uPow k I 1 • (flat b d n x).1,uPow k I 1 • (flat b d n x).2) := by
  let v := (dg b d n).symm x
  have hx : dg b d n v = x := (dg b d n).apply_symm_apply x
  have hu : nativeDegreeTwoUp33 b d n (dg b d n v) =
      dg b d (n+2) (actualTwoPeriodFibreShift33 d g n v) := by
    simp [nativeDegreeTwoUp33]
  rw [←hx,hu,dg_apply,dg_apply]
  have e : forget (actualTwoPeriodFibreShift33 d g n v).val = forget v.val :=
    relativeForget_shift33 (factor d) v.val
  rw [e]
  cases d
  · change (read k I (n+2) (forget v.val),0) =
      (uPow k I 1 • read k I n (forget v.val),
       uPow k I 1 • (0 : ordinary k I))
    have h := read_shift (n:=n) 1 (forget v.val)
    rw [show 2*(1:ℤ)+n=n+2 by omega] at h
    rw [h,smul_zero]
  · change (read k I (n+2) (forget v.val),read k I (n+2-1) (forget v.val)) =
      (uPow k I 1 • read k I n (forget v.val),uPow k I 1 • read k I (n-1) (forget v.val))
    have h := read_shift (n:=n) 1 (forget v.val)
    have h' := read_shift (n:=n-1) 1 (forget v.val)
    rw [show 2*(1:ℤ)+n=n+2 by omega] at h
    rw [show 2*(1:ℤ)+(n-1)=n+2-1 by omega] at h'
    exact Prod.ext h h'

/-- The compatibility in Remark3.3 is the SAME native operator period,
not merely an equality of period classes in H*. -/
def NativeActualPeriodCompatible33 (P : ActualPeriodicDG33 (model b d)) : Prop :=
  ∀ n x, flat b d (n+2) (P.period.up n x) =
    (uPow k I 1 • (flat b d n x).1,uPow k I 1 • (flat b d n x).2)

theorem nativeActualPeriodCompatibility_iff33 (P : ActualPeriodicDG33 (model b d)) :
    NativeActualPeriodCompatible33 b d P ↔
      ∀ n x, P.period.up n x=nativeDegreeTwoUp33 b d n x := by
  constructor
  · intro h n x
    apply flat_inj b d (n+2)
    exact (h n x).trans (nativeDegreeTwoUp_flat33 b d n x).symm
  · intro h n x
    rw [h]
    exact nativeDegreeTwoUp_flat33 b d n x

#print axioms nativeFoldedCoordinates33
#print axioms nativeDegreeTwoUp_flat33
#print axioms nativeActualPeriodCompatibility_iff33
end HigherReconstruction.Characteristic.K.HExt.KoszulModel
