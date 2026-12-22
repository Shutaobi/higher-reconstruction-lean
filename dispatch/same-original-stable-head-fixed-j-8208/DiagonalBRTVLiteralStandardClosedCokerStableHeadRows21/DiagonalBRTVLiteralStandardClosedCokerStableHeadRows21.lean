import HigherReconstruction.DiagonalBRTVLiteralStableCokerHeadSignedIncl21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerExactRowsCompare21

/-! Rebase the original same-j_Q two-row diagram along the same
stable first arrow. The unchanged bottom exact row is normalized
by subtracting i_W d from its vertical free leg, where d is the
native odd homotopy factor, not a relative-injectivity choice.

This is an original fixed-top comparison. For an arbitrary
geometric triangle one must still choose its stable representatives
and compare a different suspension injection when present. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStableHeadRowsTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStableHeadRowsTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_equivOfStableHeadRows21
    (a : (ℒ).ZMap Q T 0) (hnz : Function.Injective (fun x : P k I => F*x))
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (hc : ∃ N : Coh R, Module.Projective R N.M ∧
      ∃ (u : (s.entryCok Q.down).M →ₗ[R] N.M) (v : N.M →ₗ[R] (s.entryCok T.down).M),
        g - s.onLiteralClosedCoker31 a = v.comp u)
    {W : Type u} [AddCommGroup W] [Module R W]
    (iW : (s.entryCok T.down).M →ₗ[R] W)
    (bW : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] W)
    (pW : W →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (hl : ∀ x, iW (g x) = bW (literalShiftInclR31 s Q.down x))
    (hr : ∀ z, pW (bW z) = literalSignedShiftQuotientR21 s Q.down z)
    (hinj : Function.Injective iW) (hex : Function.Exact iW pW) :
    ∃ (d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M)
      (e : (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down).M ≃ₗ[R] W),
      g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down) ∧
      (∀ y, e (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i y) = iW y) ∧
      (∀ z, e (literalStandardClosedCokerBottomR21 s a z) = bW z - iW (d z)) ∧
      (∀ x, pW (e x) = s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a) x) := by
  obtain ⟨d,hd⟩ := literalStableCokerHead_factorsThroughSignedIncl21 s a hnz g hc
  let j := literalShiftInclR31 s Q.down
  let b := bW - iW.comp d
  have hL (x : (s.entryCok Q.down).M) :
      iW (s.onLiteralClosedCoker31 a x) = b (j x) := by
    have hdx : g x - s.onLiteralClosedCoker31 a x = d (j x) := LinearMap.congr_fun hd x
    have hdx' : g x - d (j x) = s.onLiteralClosedCoker31 a x :=
      sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hdx).trans (add_comm _ _))
    change iW (s.onLiteralClosedCoker31 a x) = bW (j x) - iW (d (j x))
    rw [← hl x,← map_sub,hdx']
  have hR (z : (s.literalShiftFreeCoh31 Q.down).M) :
      pW (b z) = literalSignedShiftQuotientR21 s Q.down z := by
    change pW (bW z - iW (d z)) = literalSignedShiftQuotientR21 s Q.down z
    rw [map_sub,hr z,(hex _).mpr ⟨d z,rfl⟩,sub_zero]
  obtain ⟨e,hi,hb,hp⟩ :=
    literalStandardClosedCoker_equivOfExactRows21 s a hnz iW b pW hL hR hinj hex
  exact ⟨d,e,hd,hi,hb,hp⟩

#print axioms literalStandardClosedCoker_equivOfStableHeadRows21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
