import HigherReconstruction.DiagonalBRTVNativeTestPeriodicContravariance31

/-! The six exactness laws apply to the actual native original Test
triangle in its actual Periodic Cat. This only identifies this
native Dist predicate, not an independent geometric thick structure. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} {T : Table.{u,u,v} k S} {X Y Z : S}
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "gr" => actualNativeTestPeriodicGrade31 T

theorem actualNativeTestPeriodicTriangle31 (t : T.Test X Y Z) (ht : t.represents) :
    (C₀).Triangle
        (gr X Y 0 (Table.degreeZero t.f)).val (gr Y Z 0 (Table.degreeZero t.i)).val
        (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).val where
  dist := actualNativeTestPeriodicDist_of_test31 T t ht
  ga := (gr X Y 0 (Table.degreeZero t.f)).property
  gb := (gr Y Z 0 (Table.degreeZero t.i)).property
  gc := (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).property
  cov₁ W n := actualNativeTestPeriodic_covFirst31 t ht W n
  cov₂ W n := actualNativeTestPeriodic_covMiddle31 t ht W n
  cov₃ W n := actualNativeTestPeriodic_covTail31 t ht W n
  ctr₁ W n := actualNativeTestPeriodic_ctrFirst31 t ht W (n+(-1)) n (by omega)
  ctr₂ W n := actualNativeTestPeriodic_ctrMiddle31 t ht W (n+(-1)) n (by omega)
  ctr₃ W n := actualNativeTestPeriodic_ctrTail31 t ht W n

theorem actualNativeTestPeriodicDist_iff_Triangle31
    (a : (C₀).Hom X Y) (b : (C₀).Hom Y Z) (d : (C₀).Hom Z X) :
      (C₀).Dist a b d ↔ (C₀).Triangle a b d := by
  constructor
  · intro h
    obtain ⟨t,ht,ha,hb,hd⟩ := h
    rw [ha,hb,hd]
    exact actualNativeTestPeriodicTriangle31 t ht
  · exact fun h => h.dist

#print axioms actualNativeTestPeriodicTriangle31
#print axioms actualNativeTestPeriodicDist_iff_Triangle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
