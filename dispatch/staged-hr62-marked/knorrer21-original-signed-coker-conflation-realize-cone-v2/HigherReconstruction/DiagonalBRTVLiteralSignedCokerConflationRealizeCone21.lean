import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerExactRowsCompare21
import HigherReconstruction.DiagonalBRTVLiteralShiftMiddleProjective21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31

/-! Normalize an actual ordinary conflation with right endpoint the
original signed suspension Coker. The middle W and its two maps remain
fixed. Lift the quotient along the original projective middle; extract
the first map through the actual kernel, and only then lift to a
literal closed arrow. No geometric Dist/Extends hypothesis is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Label F) (aAff : Affine F)
private abbrev literalConflationConeTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalConflationConeTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include aAff in
theorem literalSignedCokerConflation_realizeCone21 (W : Coh R)
    (bot : Slice R (s.entryCok T.down).M W.M
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M) :
    ∃ (a : (ℒ).ZMap Q T 0) (b : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] W.M),
      (∀ x, bot.i (s.onLiteralClosedCoker31 a x) = b (literalShiftInclR31 s Q.down x)) ∧
      (∀ z, bot.p (b z) = literalSignedShiftQuotientR21 s Q.down z) ∧
      ∃ e : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M ≃ₗ[R] W.M,
        (∀ y, e (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = bot.i y) ∧
        (∀ z, e (literalStandardClosedCokerBottomR21 s a z) = b z) ∧
        (∀ w, bot.p (e w) = s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a) w) := by
  let A := s.entryCok Q.down
  let J := s.literalShiftFreeCoh31 Q.down
  let S := s.entryCok (Factor.literalSuspendFactor31 Q.down)
  let top : Slice R A.M J.M S.M := literalSignedShiftSlice21 s Q aAff
  letI : Module.Projective R J.M := literalShiftFreeCoh_projective21 s Q.down
  obtain ⟨b,hb⟩ := Module.projective_lifting_property bot.p top.p bot.onto
  have hr (z : J.M) : bot.p (b z) = top.p z := DFunLike.congr_fun hb z
  have hk (x : A.M) : bot.p ((b.comp top.i) x) = 0 :=
    (hr (top.i x)).trans (top.zero x)
  obtain ⟨g,hg⟩ := bot.factor (b.comp top.i) hk
  obtain ⟨a,ha⟩ := originalLiteralCoker_lift31 (Q:=Q) (T:=T) s aAff.nonzerodivisor g
  have hl (x : A.M) :
      bot.i (s.onLiteralClosedCoker31 a x) = b (literalShiftInclR31 s Q.down x) :=
    (congrArg (fun y => bot.i y) (LinearMap.congr_fun ha x)).trans (hg x)
  obtain ⟨e,hi,hfree,hq⟩ := literalStandardClosedCoker_equivOfExactRows21 s a
    aAff.nonzerodivisor bot.i b bot.p hl hr bot.inj bot.exactness
  exact ⟨a,b,hl,hr,e,hi,hfree,hq⟩

#print axioms literalSignedCokerConflation_realizeCone21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
