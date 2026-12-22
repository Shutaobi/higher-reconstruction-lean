import HigherReconstruction.DiagonalBRTVActualCoverFreePartProjective31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokEvenCover31
import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31

/-! The End class of each closed original literal matrix is read
in precisely the stable quotient defined by its real even-part
Coker cover. Equality and onto are consequences of the actual
closed-lift and boundary lemmas, not a presumed StableEnd iso. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 160000
private abbrev literalCokerEndTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalCokerEndTable31 F
local notation "c" => actualLiteralEntryCokEvenCover31 s Q.down

theorem actualLiteralCokerEndClass_freePart31 (x y : (ℒ).ZMap Q Q 0)
    (hnz : Function.Injective (fun p : P k I => F*p)) :
    Table.degreeZero x = Table.degreeZero y ↔
      s.onLiteralClosedCoker31 x - s.onLiteralClosedCoker31 y ∈ (c).freePart :=
  (s.originalLiteralStableCoker_class_iff31 x y hnz).trans
    (cover_freePart_iff_finite_projective31 (c) _).symm

theorem actualLiteralCokerEndClass_coverQuotient31 (x y : (ℒ).ZMap Q Q 0)
    (hnz : Function.Injective (fun p : P k I => F*p)) :
    Table.degreeZero x = Table.degreeZero y ↔
      (c).freePart.mkQ (s.onLiteralClosedCoker31 x) =
        (c).freePart.mkQ (s.onLiteralClosedCoker31 y) := by
  rw [s.actualLiteralCokerEndClass_freePart31 x y hnz]
  constructor
  · intro h
    have z := (Submodule.Quotient.mk_eq_zero ((c).freePart)).mpr h
    change (c).freePart.mkQ (s.onLiteralClosedCoker31 x - s.onLiteralClosedCoker31 y) = 0 at z
    rw [map_sub,sub_eq_zero] at z
    exact z
  · intro h
    apply (Submodule.Quotient.mk_eq_zero ((c).freePart)).mp
    change (c).freePart.mkQ (s.onLiteralClosedCoker31 x - s.onLiteralClosedCoker31 y) = 0
    rw [map_sub,h,sub_self]

theorem actualLiteralCokerEndClass_coverOnto31
    (hnz : Function.Injective (fun p : P k I => F*p)) :
    Function.Surjective (fun x : (ℒ).ZMap Q Q 0 => (c).freePart.mkQ (s.onLiteralClosedCoker31 x)) := by
  intro z
  obtain ⟨a,rfl⟩ := (c).freePart.mkQ_surjective z
  obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 hnz a
  exact ⟨x,congrArg ((c).freePart.mkQ) hx⟩

#print axioms actualLiteralCokerEndClass_freePart31
#print axioms actualLiteralCokerEndClass_coverQuotient31
#print axioms actualLiteralCokerEndClass_coverOnto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
