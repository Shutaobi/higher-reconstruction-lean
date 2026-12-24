import HigherReconstruction.PaperJoins.Sec033ActualNativeFoldedKoszulDiffMulSameRawArrays

/-! The fixed period action on each original primitive Koszul dg End
is the literal native multiplication by the same u. Construct its
complete periodic structure from the verified native shift, differential
and multiplication coordinates; no user-provided compatibility witness
or new dg structure is needed at the two endpoints. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.KoszulModel
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open Axis Axis.Hyper Axis.Residual DiagonalEnriched DiagonalOrdinary
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
variable (b : I→MvPowerSeries I k) (d : Bool)
set_option maxHeartbeats 1100000
set_option maxRecDepth 3800

private theorem nativeFoldedCoords_heq33 {n m : ℤ} (e : n=m)
    {x : (model b d).c.X n} {y : (model b d).c.X m}
    (h : (nativeFoldedCoordinates33 b d n x).val=(nativeFoldedCoordinates33 b d m y).val) :
    HEq x y := by
  subst m
  apply heq_of_eq
  apply (nativeFoldedCoordinates33 b d n).injective
  exact Subtype.ext h

theorem nativeDegreeTwoUp_commute33 (n : ℤ) (x : (model b d).c.X n) :
    HEq ((model b d).c.d (n+2) (nativeDegreeTwoUp33 b d n x))
      (nativeDegreeTwoUp33 b d (n+1) ((model b d).c.d n x)) := by
  apply nativeFoldedCoords_heq33 b d (show (n+2)+1=(n+1)+2 by omega)
  rw [nativeFoldedCoordinates_diff33,nativeFoldedCoordinates_period33,
    nativeFoldedCoordinates_period33,nativeFoldedCoordinates_diff33]

private theorem nativeFoldedCoordinates_mul_unsigned33 {p q n : ℤ} (e : p+q=n)
    (x : (model b d).c.X p) (y : (model b d).c.X q) :
    (nativeFoldedCoordinates33 b d n ((model b d).m e x y)).val =
      koszulSign k (p-1) • HigherReconstruction.BarVariation.taylor (relativeFoldArray33 d (operations b d))
        (HigherReconstruction.BarTriangular.letter (nativeFoldedCoordinates33 b d p x).val *
          HigherReconstruction.BarTriangular.letter (nativeFoldedCoordinates33 b d q y).val) := by
  have h := nativeFoldedCoordinates_mul33 b d e x y
  rw [map_smul] at h
  change koszulSign k (p-1) • (nativeFoldedCoordinates33 b d n ((model b d).m e x y)).val = _ at h
  rw [←h,sign_smul_involutive]

theorem nativeDegreeTwoUp_mul_left33 (p q : ℤ)
    (x : (model b d).c.X p) (y : (model b d).c.X q) :
    HEq ((model b d).m (rfl : (p+2)+q=(p+2)+q) (nativeDegreeTwoUp33 b d p x) y)
      (nativeDegreeTwoUp33 b d (p+q) ((model b d).m (rfl : p+q=p+q) x y)) := by
  apply nativeFoldedCoords_heq33 b d (show (p+2)+q=(p+q)+2 by omega)
  rw [nativeFoldedCoordinates_mul_unsigned33,nativeFoldedCoordinates_period33,
    nativeFoldedCoordinates_period33,nativeFoldedCoordinates_mul_unsigned33]
  rw [show p+2-1=(p-1)+2*1 by ring,sign_even]

theorem nativeDegreeTwoUp_mul_right33 (p q : ℤ)
    (x : (model b d).c.X p) (y : (model b d).c.X q) :
    HEq ((model b d).m (rfl : p+(q+2)=p+(q+2)) x (nativeDegreeTwoUp33 b d q y))
      (nativeDegreeTwoUp33 b d (p+q) ((model b d).m (rfl : p+q=p+q) x y)) := by
  apply nativeFoldedCoords_heq33 b d (show p+(q+2)=(p+q)+2 by omega)
  rw [nativeFoldedCoordinates_mul_unsigned33,nativeFoldedCoordinates_period33,
    nativeFoldedCoordinates_period33,nativeFoldedCoordinates_mul_unsigned33]

/-- The canonical fixed Laurent action on the actual selected End algebra,
including differential and both multiplication laws on every degree. -/
def nativeActualPeriodicDG33 : ActualPeriodicDG33 (model b d) where
  period :=
    { up := nativeDegreeTwoUp33 b d
      commute := nativeDegreeTwoUp_commute33 b d }
  mul_left := nativeDegreeTwoUp_mul_left33 b d
  mul_right := nativeDegreeTwoUp_mul_right33 b d

theorem nativeActualPeriodicDGCompatible33 :
    NativeActualPeriodCompatible33 b d (nativeActualPeriodicDG33 b d) :=
  nativeDegreeTwoUp_flat33 b d

#print axioms nativeDegreeTwoUp_commute33
#print axioms nativeDegreeTwoUp_mul_left33
#print axioms nativeDegreeTwoUp_mul_right33
#print axioms nativeActualPeriodicDG33
#print axioms nativeActualPeriodicDGCompatible33
end HigherReconstruction.Characteristic.K.HExt.KoszulModel
