import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableClassRead31

/-! The actual original literal H⁰ End and its Coker's actual stable
End quotient have the same classes. The comparison uses the original
closed matrix of each representative, and its read follows from
the exact class criterion, not from the chosen representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (pick cls_pick)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 160000
private abbrev literalStableEndTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalStableEndTable31 F
local notation "C" => actualLiteralEntryCokEvenCover31 s Q.down

def actualLiteralCokerEndCoverEquiv31
    (hnz : Function.Injective (fun p : P k I => F*p)) :
    (ℒ).Hom Q Q 0 ≃ (C).stable := by
  let D := (ℒ).hom Q Q
  refine Equiv.ofBijective
    (fun z : (ℒ).Hom Q Q 0 => (C).freePart.mkQ (s.onLiteralClosedCoker31 (pick D 0 z))) ?_
  constructor
  · intro x y hx
    have h := (s.actualLiteralCokerEndClass_coverQuotient31 (pick D 0 x) (pick D 0 y) hnz).mpr hx
    change DiagonalClasses.cls D 0 (pick D 0 x) = DiagonalClasses.cls D 0 (pick D 0 y) at h
    rw [cls_pick,cls_pick] at h
    exact h
  · intro z
    obtain ⟨x,hx⟩ := s.actualLiteralCokerEndClass_coverOnto31 (Q:=Q) hnz z
    refine ⟨Table.degreeZero x,?_⟩
    have h := (s.actualLiteralCokerEndClass_coverQuotient31 (pick D 0 (Table.degreeZero x)) x hnz).mp
      (cls_pick (Table.degreeZero x))
    exact h.trans hx

theorem actualLiteralCokerEndCoverEquiv_read31
    (hnz : Function.Injective (fun p : P k I => F*p))
    (x : (ℒ).ZMap Q Q 0) :
    s.actualLiteralCokerEndCoverEquiv31 hnz (Table.degreeZero x) =
      (C).freePart.mkQ (s.onLiteralClosedCoker31 x) := by
  change (C).freePart.mkQ (s.onLiteralClosedCoker31 (pick ((ℒ).hom Q Q) 0 (Table.degreeZero x))) = _
  exact (s.actualLiteralCokerEndClass_coverQuotient31
    (pick ((ℒ).hom Q Q) 0 (Table.degreeZero x)) x hnz).mp (cls_pick (Table.degreeZero x))

#print axioms actualLiteralCokerEndCoverEquiv31
#print axioms actualLiteralCokerEndCoverEquiv_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
