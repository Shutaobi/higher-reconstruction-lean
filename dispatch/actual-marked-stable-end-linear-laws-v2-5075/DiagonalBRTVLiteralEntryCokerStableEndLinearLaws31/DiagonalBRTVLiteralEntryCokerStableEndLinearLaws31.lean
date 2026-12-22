import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableEndEquiv31
import HigherReconstruction.DiagonalBRTVLiteralCokerScalar31

/-! Isolate additivity and scalarity on the already verified literal
H⁰ comparison, with no restricted instance until the final assembly.
The inner equalities are finite module map equalities and retain
the exact original Coker quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cls pick cls_pick)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 170000
private abbrev literalStableLawsEndTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalStableLawsEndTable31 F
local notation "C" => actualLiteralEntryCokEvenCover31 s Q.down

private theorem literalStableCover_onClosed_add31 (x y : (ℒ).ZMap Q Q 0) :
    (C).freePart.mkQ (s.onLiteralClosedCoker31 (x+y)) =
      (C).freePart.mkQ (s.onLiteralClosedCoker31 x) + (C).freePart.mkQ (s.onLiteralClosedCoker31 y) := by
  have h := s.onLiteralClosedCoker_sub31 (x+y) y
  rw [add_sub_cancel_right] at h
  exact (congrArg (C).freePart.mkQ (eq_sub_iff_add_eq.mp h).symm).trans
    (map_add (C).freePart.mkQ _ _)

private theorem literalStableCover_onClosed_smul31 (r : k) (x : (ℒ).ZMap Q Q 0) :
    (C).freePart.mkQ (s.onLiteralClosedCoker31 (r • x)) =
      (algebraMap k R r) • (C).freePart.mkQ (s.onLiteralClosedCoker31 x) :=
  (congrArg (C).freePart.mkQ (s.onLiteralClosedCoker_smul31 r x)).trans
    (map_smul (C).freePart.mkQ _ _)

theorem actualLiteralCokerEndCoverEquiv_add31
    (hnz : Function.Injective (fun z : P k I => F*z)) (u v : (ℒ).Hom Q Q 0) :
    s.actualLiteralCokerEndCoverEquiv31 hnz (u+v) =
      s.actualLiteralCokerEndCoverEquiv31 hnz u + s.actualLiteralCokerEndCoverEquiv31 hnz v := by
  let D := (ℒ).hom Q Q
  let g : (ℒ).Hom Q Q 0 ≃ (C).stable := s.actualLiteralCokerEndCoverEquiv31 (Q:=Q) hnz
  change g (u+v) = g u + g v
  let x := pick D 0 u
  let y := pick D 0 v
  have hx : cls D 0 x = u := cls_pick u
  have hy : cls D 0 y = v := cls_pick v
  have he : cls D 0 (x+y) = u+v := (map_add (cls D 0) x y).trans (congrArg₂ (·+·) hx hy)
  have h₁ : g u = (C).freePart.mkQ (s.onLiteralClosedCoker31 x) :=
    (congrArg g hx.symm).trans (s.actualLiteralCokerEndCoverEquiv_read31 hnz x)
  have h₂ : g v = (C).freePart.mkQ (s.onLiteralClosedCoker31 y) :=
    (congrArg g hy.symm).trans (s.actualLiteralCokerEndCoverEquiv_read31 hnz y)
  calc
    g (u+v) = g (cls D 0 (x+y)) := congrArg g he.symm
    _ = (C).freePart.mkQ (s.onLiteralClosedCoker31 (x+y)) :=
      s.actualLiteralCokerEndCoverEquiv_read31 hnz (x+y)
    _ = _ := (literalStableCover_onClosed_add31 s x y).trans (congrArg₂ (·+·) h₁.symm h₂.symm)

theorem actualLiteralCokerEndCoverEquiv_algebra_smul31
    (hnz : Function.Injective (fun z : P k I => F*z)) (r : k) (u : (ℒ).Hom Q Q 0) :
    s.actualLiteralCokerEndCoverEquiv31 hnz (r • u) =
      (algebraMap k R r) • s.actualLiteralCokerEndCoverEquiv31 hnz u := by
  let D := (ℒ).hom Q Q
  let g : (ℒ).Hom Q Q 0 ≃ (C).stable := s.actualLiteralCokerEndCoverEquiv31 (Q:=Q) hnz
  change g (r • u) = (algebraMap k R r) • g u
  let x := pick D 0 u
  have hx : cls D 0 x = u := cls_pick u
  have he : cls D 0 (r • x) = r • u := (map_smul (cls D 0) r x).trans (congrArg (r • ·) hx)
  have h₁ : g u = (C).freePart.mkQ (s.onLiteralClosedCoker31 x) :=
    (congrArg g hx.symm).trans (s.actualLiteralCokerEndCoverEquiv_read31 hnz x)
  calc
    g (r • u) = g (cls D 0 (r • x)) := congrArg g he.symm
    _ = (C).freePart.mkQ (s.onLiteralClosedCoker31 (r • x)) :=
      s.actualLiteralCokerEndCoverEquiv_read31 hnz (r • x)
    _ = _ := (literalStableCover_onClosed_smul31 s r x).trans (congrArg ((algebraMap k R r) • ·) h₁.symm)

#print axioms actualLiteralCokerEndCoverEquiv_add31
#print axioms actualLiteralCokerEndCoverEquiv_algebra_smul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
