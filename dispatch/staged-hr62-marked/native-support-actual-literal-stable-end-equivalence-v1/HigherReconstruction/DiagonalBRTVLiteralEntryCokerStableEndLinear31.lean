import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableEndEquiv31
import HigherReconstruction.DiagonalBRTVLiteralCokerScalar31

/-! Actual k-linearity of the original literal End StableEnd read,
with the k-action on the actual R-module quotient restricted along
the original algebra map. Matrix addition and scalar action are
read using the same closed representatives before the quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cls pick cls_pick)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 170000
private abbrev literalStableLinearEndTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalStableLinearEndTable31 F
local notation "C" => actualLiteralEntryCokEvenCover31 s Q.down

private theorem actualLiteralCokerEndOnClosed_add31 (x y : (ℒ).ZMap Q Q 0) :
    s.onLiteralClosedCoker31 (x+y) = s.onLiteralClosedCoker31 x + s.onLiteralClosedCoker31 y := by
  have h := s.onLiteralClosedCoker_sub31 (x+y) y
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

def actualLiteralCokerEndCoverLinearEquiv31
    (hnz : Function.Injective (fun p : P k I => F*p)) :
    letI : Module k (C).stable := Module.compHom (C).stable (algebraMap k R)
    (ℒ).Hom Q Q 0 ≃ₗ[k] (C).stable := by
  letI : Module k (C).stable := Module.compHom (C).stable (algebraMap k R)
  let D := (ℒ).hom Q Q
  let g := s.actualLiteralCokerEndCoverEquiv31 (Q:=Q) hnz
  refine { toEquiv := g, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    let x := pick D 0 u
    let y := pick D 0 v
    have hx : cls D 0 x = u := cls_pick u
    have hy : cls D 0 y = v := cls_pick v
    have he : cls D 0 (x+y) = u+v := by rw [map_add,hx,hy]
    calc
      g (u+v) = g (Table.degreeZero (x+y)) := congrArg g he.symm
      _ = (C).freePart.mkQ (s.onLiteralClosedCoker31 (x+y)) :=
        s.actualLiteralCokerEndCoverEquiv_read31 hnz (x+y)
      _ = (C).freePart.mkQ (s.onLiteralClosedCoker31 x) +
          (C).freePart.mkQ (s.onLiteralClosedCoker31 y) := by
        rw [actualLiteralCokerEndOnClosed_add31, map_add]
      _ = g u + g v := by
        rw [← s.actualLiteralCokerEndCoverEquiv_read31 hnz x,
          ← s.actualLiteralCokerEndCoverEquiv_read31 hnz y]
        exact congrArg₂ (·+·) (congrArg g hx) (congrArg g hy)
  · intro r u
    let x := pick D 0 u
    have hx : cls D 0 x = u := cls_pick u
    have he : cls D 0 (r • x) = r • u := by rw [map_smul,hx]
    change g (r • u) = (algebraMap k R r) • g u
    calc
      _ = g (Table.degreeZero (r • x)) := congrArg g he.symm
      _ = (C).freePart.mkQ (s.onLiteralClosedCoker31 (r • x)) :=
        s.actualLiteralCokerEndCoverEquiv_read31 hnz (r • x)
      _ = (algebraMap k R r) • (C).freePart.mkQ (s.onLiteralClosedCoker31 x) := by
        rw [s.onLiteralClosedCoker_smul31 r x,map_smul]
      _ = (algebraMap k R r) • g u := by
        rw [← s.actualLiteralCokerEndCoverEquiv_read31 hnz x]
        exact congrArg (fun z => (algebraMap k R r) • g z) hx

#print axioms actualLiteralCokerEndCoverLinearEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
