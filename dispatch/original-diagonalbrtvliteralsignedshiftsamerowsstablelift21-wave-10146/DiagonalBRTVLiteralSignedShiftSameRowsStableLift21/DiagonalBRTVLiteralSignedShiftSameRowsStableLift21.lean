import HigherReconstruction.DiagonalBRTVLiteralClosedOddShiftInclNatural21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftQuotientNatural21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVFiniteProjectiveFactorStableClassRead21

/-! The geometric stable suspension map for the two original projective
rows is independent of the middle lift. Its class is that of the exact
signed Coker arrow used by the canonical marked diagram, with the
difference explicitly factoring through the same target free middle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
  {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}

local notation "φ₀" => (algebraMap k (P k I))
local notation "sNulls" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls
private abbrev shiftIndFreedom21 (V : Z2.Label F) : Type u :=
  (s.literalShiftFreeCoh31 V.down).M
private abbrev shiftIndCoker21 (V : Z2.Label F) : Type u :=
  (s.entryCok (Factor.literalSuspendFactor31 V.down)).M
local notation "JQ" => shiftIndFreedom21 s Q
local notation "JT" => shiftIndFreedom21 s T
local notation "SQ" => shiftIndCoker21 s Q
local notation "ST" => shiftIndCoker21 s T
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShiftSameRows_liftDifference21 (aAff : Affine F)
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) (ell : JQ →ₗ[R] JT) (b : SQ →ₗ[R] ST)
    (hl : ∀ x, ell (literalShiftInclR31 s Q.down x) =
      literalShiftInclR31 s T.down (s.onLiteralClosedCoker31 a x))
    (hr : ∀ z, b (literalSignedShiftQuotientR21 s Q.down z) =
      literalSignedShiftQuotientR21 s T.down (ell z)) :
    ∃ d : SQ →ₗ[R] JT,
      b - s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a) =
        (literalSignedShiftQuotientR21 s T.down).comp d := by
  let e : Slice R (s.entryCok Q.down).M JQ SQ := literalSignedShiftSlice21 s Q aAff
  let qQ : JQ →ₗ[R] SQ := literalSignedShiftQuotientR21 s Q.down
  let qT : JT →ₗ[R] ST := literalSignedShiftQuotientR21 s T.down
  let v : JQ →ₗ[R] JT := literalClosedOddFreeShiftMapR21 s a
  let w : SQ →ₗ[R] ST := s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)
  change ∃ d : SQ →ₗ[R] JT, b - w = qT.comp d
  have hz (x : (s.entryCok Q.down).M) : (ell - v) (e.i x) = 0 := by
    let j := literalShiftInclR31 s Q.down
    have h₀ : v (j x) = literalShiftInclR31 s T.down (s.onLiteralClosedCoker31 a x) :=
      literalSignedShiftIncl_closedOddMap_natural21 s a x
    change ell (j x) - v (j x) = 0
    exact sub_eq_zero.mpr ((hl x).trans h₀.symm)
  obtain ⟨d,hd⟩ := e.descend (ell-v) hz
  refine ⟨d, LinearMap.ext fun y => ?_⟩
  obtain ⟨z,hz'⟩ := literalSignedShiftQuotientR_surjective21 s Q.down y
  have hy : qQ z = y := hz'
  have hdz : d (qQ z) = ell z - v z := hd z
  have hb : b (qQ z) = qT (ell z) := hr z
  have hw : w (qQ z) = qT (v z) :=
    (literalSignedShiftQuotient_closedOddMap_natural21 s a z).symm
  calc
    (b - w) y = b (qQ z) - w (qQ z) :=
      congrArg (fun t : SQ => b t - w t) hy.symm
    _ = qT (ell z) - qT (v z) := congrArg₂ (· - ·) hb hw
    _ = qT (ell z - v z) := (map_sub qT (ell z) (v z)).symm
    _ = (qT.comp d) y :=
      (congrArg (fun t : JT => qT t) hdz.symm).trans
        (congrArg (fun t : SQ => qT (d t)) hy)

theorem literalSignedShiftSameRows_class21 (aAff : Affine F)
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) (ell : JQ →ₗ[R] JT) (b : SQ →ₗ[R] ST)
    (hl : ∀ x, ell (literalShiftInclR31 s Q.down x) =
      literalShiftInclR31 s T.down (s.onLiteralClosedCoker31 a x))
    (hr : ∀ z, b (literalSignedShiftQuotientR21 s Q.down z) =
      literalSignedShiftQuotientR21 s T.down (ell z)) :
    (sNulls R SQ ST).mkQ b = (sNulls R SQ ST).mkQ
      (s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)) := by
  letI : Module.Projective R JT := literalShiftFreeCoh_projective21 s T.down
  letI : Module.Finite R JT := (s.literalShiftFreeCoh31 T.down).finite
  obtain ⟨d,hd⟩ := literalSignedShiftSameRows_liftDifference21 s aAff a ell b hl hr
  exact _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.mkQ_eq_of_finiteProjectiveFactor21
    b (s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)) d
    (literalSignedShiftQuotientR21 s T.down) hd

#print axioms literalSignedShiftSameRows_liftDifference21
#print axioms literalSignedShiftSameRows_class21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
