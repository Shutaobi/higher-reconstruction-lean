import HigherReconstruction.DiagonalBRTVNativeTestPeriodicCovariance31
import HigherReconstruction.DiagonalBRTVNativeTestDualClassX21
import HigherReconstruction.DiagonalBRTVNativeTestDualClassZ21
import HigherReconstruction.DiagonalBRTVNativeTestDualClassY21

/-! All three contravariant periodic rows of the very same
represented native Test. Only the already-checked grade equivalence
converts the actual cohomology spaces into periodic grades. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} {T : Table.{u,u,v} k S}
variable {X Y Z : S} (t : T.Test X Y Z)
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "gr" => actualNativeTestPeriodicGrade31 T

private theorem nativeTestDualPeriodic_preZero21 {A B W : S} (b : T.ZMap A B 0)
    {n : ℤ} (x : T.Hom B W n) :
    (C₀).pre (gr A B 0 (Table.degreeZero b)).property W n n (zero_add n) (gr B W n x) =
      gr A W n (T.comp (add_zero n) x (Table.degreeZero b)) :=
  actualNativeTestPeriodicGrade_pre31 T (zero_add n) (Table.degreeZero b) x

theorem nativeTestDualPeriodic_ctrFirst21 (ht : t.represents) (W : S) {n m : ℤ} (e : n+1=m) :
    HigherReconstruction.Periodic.Exact
      ((C₀).pre (gr X Y 0 (Table.degreeZero t.f)).property W n n (zero_add n))
      ((C₀).pre (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).property W n m
        (show (0+1)+n=m by omega)) :=
  exact_periodicGrade31 (gr Y W n) (gr X W n) (gr Z W m)
    (fun v => T.comp (add_zero n) v (Table.degreeZero t.f))
    (fun x => T.comp (show n+(0+1)=m by omega) x (actualNativeTestConnectingClass31 t ht)) _ _
    (nativeTestDualPeriodic_preZero21 t.f)
    (fun x => actualNativeTestPeriodicGrade_pre31 T
      (show (0+1)+n=m by omega) (actualNativeTestConnectingClass31 t ht) x)
    (nativeTestDual_X_exactAt21 t ht W e)

theorem nativeTestDualPeriodic_ctrMiddle21 (ht : t.represents) (W : S) {n m : ℤ} (e : n+1=m) :
    HigherReconstruction.Periodic.Exact
      ((C₀).pre (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).property W n m
        (show (0+1)+n=m by omega))
      ((C₀).pre (gr Y Z 0 (Table.degreeZero t.i)).property W m m (zero_add m)) :=
  exact_periodicGrade31 (gr X W n) (gr Z W m) (gr Y W m)
    (fun x => T.comp (show n+(0+1)=m by omega) x (actualNativeTestConnectingClass31 t ht))
    (fun z => T.comp (add_zero m) z (Table.degreeZero t.i)) _ _
    (fun x => actualNativeTestPeriodicGrade_pre31 T
      (show (0+1)+n=m by omega) (actualNativeTestConnectingClass31 t ht) x)
    (nativeTestDualPeriodic_preZero21 t.i)
    (nativeTestDual_Z_exactAt21 t ht W e)

theorem nativeTestDualPeriodic_ctrTail21 (ht : t.represents) (W : S) (n : ℤ) :
    HigherReconstruction.Periodic.Exact
      ((C₀).pre (gr Y Z 0 (Table.degreeZero t.i)).property W n n (zero_add n))
      ((C₀).pre (gr X Y 0 (Table.degreeZero t.f)).property W n n (zero_add n)) :=
  exact_periodicGrade31 (gr Z W n) (gr Y W n) (gr X W n)
    (fun z => T.comp (add_zero n) z (Table.degreeZero t.i))
    (fun v => T.comp (add_zero n) v (Table.degreeZero t.f)) _ _
    (nativeTestDualPeriodic_preZero21 t.i) (nativeTestDualPeriodic_preZero21 t.f)
    (nativeTestDual_Y_exact21 t ht W n)

#print axioms nativeTestDualPeriodic_ctrFirst21
#print axioms nativeTestDualPeriodic_ctrMiddle21
#print axioms nativeTestDualPeriodic_ctrTail21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
