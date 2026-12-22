import HigherReconstruction.DiagonalBRTVNativeTestDualPeriodic21

/-! This is an exact periodic triangle for the same three original
classes of the same represented Test, not just a Dist relation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} {T : Table.{u,u,v} k S}
variable {X Y Z : S} (t : T.Test X Y Z)
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "gr" => actualNativeTestPeriodicGrade31 T

def nativeTestPeriodicTriangle21 (ht : t.represents) :
    (C₀).Triangle
      (gr X Y 0 (Table.degreeZero t.f)).val
      (gr Y Z 0 (Table.degreeZero t.i)).val
      (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).val where
  dist := actualNativeTestPeriodicDist_of_test31 T t ht
  ga := (gr X Y 0 (Table.degreeZero t.f)).property
  gb := (gr Y Z 0 (Table.degreeZero t.i)).property
  gc := (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).property
  cov₁ := actualNativeTestPeriodic_covFirst31 t ht
  cov₂ := actualNativeTestPeriodic_covMiddle31 t ht
  cov₃ := actualNativeTestPeriodic_covTail31 t ht
  ctr₁ W n := nativeTestDualPeriodic_ctrFirst21 t ht W (show (n+(-1))+1=n by omega)
  ctr₂ W n := nativeTestDualPeriodic_ctrMiddle21 t ht W (show (n+(-1))+1=n by omega)
  ctr₃ := nativeTestDualPeriodic_ctrTail21 t ht

#print axioms nativeTestPeriodicTriangle21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
