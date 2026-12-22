import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableClassRead31

/-! Original closed zero and exact same free-cover quotient read.
Split from any larger comparison functor or isEquivalence search. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open PointRecovery PointRecovery.Morita FormalDiagonalHessian
open DiagonalClasses (cls)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 170000
private abbrev coverClassZeroTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => coverClassZeroTable31 k F

omit [Fintype I] in
theorem actualLiteralClosedCoker_zero31 {Q : Z2.Label F} :
    s.onLiteralClosedCoker31 (0 : (ℒ).ZMap Q Q 0) = 0 := by
  simpa only [sub_self] using
    s.onLiteralClosedCoker_sub31 (0 : (ℒ).ZMap Q Q 0) (0 : (ℒ).ZMap Q Q 0)

theorem actualLiteralCoker_coverZero_of_HZero31 {Q : Z2.Label F}
    (a : Affine F) (x : (ℒ).ZMap Q Q 0)
    (hx : Table.degreeZero x = (0 : (ℒ).Hom Q Q 0)) :
    (s.actualLiteralEntryCokEvenCover31 Q.down).freePart.mkQ (s.onLiteralClosedCoker31 x) = 0 := by
  let z : (ℒ).ZMap Q Q 0 := 0
  have hz : s.onLiteralClosedCoker31 z = 0 := actualLiteralClosedCoker_zero31 k s (Q:=Q)
  have hcz : Table.degreeZero z = 0 := map_zero (cls ((ℒ).hom Q Q) 0)
  have hread :=
    (s.actualLiteralCokerEndClass_coverQuotient31 x z a.nonzerodivisor).mp (hx.trans hcz.symm)
  simpa only [hz,map_zero] using hread

#print axioms actualLiteralClosedCoker_zero31
#print axioms actualLiteralCoker_coverZero_of_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
