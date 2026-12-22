import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import Batteries.Tactic.OpenPrivate

/-! Every original retained-subset coordinate descends through the
literal positive-real-affine orbit. A published chart and another
chart may use different raw representatives of the same open point;
their entire all-subset tuple, including the ordered factor slots,
has the same value. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
open private cf31ARRTWClusterShape_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31

variable {b n : ℕ}

private theorem cf31ARRTWDoubleOpenPoint_act31
    (f : CFPositiveAffine31 ℝ) (U : CFConfPlus31 ℝ b n) :
    cf31DoubleOpenPoint (cfConfPositiveAffineAct31 f U) =
      fun j => (f.val.1, (0:ℝ)) + f.val.2 • cf31DoubleOpenPoint U j := by
  funext j
  rcases j with i | j
  · apply Prod.ext
    · rfl
    · change f.val.2 * (U.air i).2 = (0:ℝ) + f.val.2 * (U.air i).2
      exact (zero_add _).symm
  · rcases j with i | j
    · apply Prod.ext
      · rfl
      · change -(f.val.2 * (U.air i).2) = (0:ℝ) + f.val.2 * (-(U.air i).2)
        rw [zero_add,mul_neg]
    · apply Prod.ext
      · rfl
      · change (0:ℝ) = 0 + f.val.2 * 0
        rw [mul_zero,add_zero]

theorem cf31ARRTWOpenEllipsoid_act31 (f : CFPositiveAffine31 ℝ)
    (U : CFConfPlus31 ℝ b n) :
    cf31ARRTWOpenEllipsoid31 (cfConfPositiveAffineAct31 f U) =
      cf31ARRTWOpenEllipsoid31 U := by
  funext S
  apply Subtype.ext
  funext j
  let V := cfConfPositiveAffineAct31 f U
  have hS : S.val.Nonempty := ⟨j.val,j.property⟩
  have hV := (cf31ARRTWOpenEllipsoid_at31 V S j).trans
    (cf31ARRTWOpenClusterToRaw31 V S.val hS j.val)
  have hU := (cf31ARRTWOpenEllipsoid_at31 U S j).trans
    (cf31ARRTWOpenClusterToRaw31 U S.val hS j.val)
  refine hV.trans ((?_ : cf31ARRTWClusterShape31 S.val (cf31DoubleOpenPoint V) j.val =
      cf31ARRTWClusterShape31 S.val (cf31DoubleOpenPoint U) j.val).trans hU.symm)
  change cf31ARRTWClusterShape31 S.val
      (cf31DoubleOpenPoint (cfConfPositiveAffineAct31 f U)) j.val = _
  rw [cf31ARRTWDoubleOpenPoint_act31]
  exact cf31ARRTWClusterShape_affine31 S.val (cf31DoubleOpenPoint U)
    (f.val.1,0) f.val.2 hS f.property j.val

def cf31ARRTWOpenOrbitEllipsoid31 (q : cf31OriginalOpenOrbit b n) :
    CF31ARRTWEllipsoidProduct31 b n :=
  Quotient.lift cf31ARRTWOpenEllipsoid31 (fun U V h => by
    obtain ⟨f,hf⟩ := h
    rw [← hf]
    exact (cf31ARRTWOpenEllipsoid_act31 f U).symm) q

theorem cf31ARRTWOpenOrbitEllipsoid_mk31 (U : CFConfPlus31 ℝ b n) :
    cf31ARRTWOpenOrbitEllipsoid31 (Quotient.mk _ U) = cf31ARRTWOpenEllipsoid31 U := rfl

/-- This is the actual same range whose closure is the compact
labelled target used in 8480. -/
theorem cf31ARRTWOpenOrbitEllipsoid_range31 :
    Set.range (cf31ARRTWOpenOrbitEllipsoid31 (b:=b) (n:=n)) =
      Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) := by
  ext w
  constructor
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | h U => exact ⟨U,hq⟩
  · rintro ⟨U,hU⟩
    exact ⟨Quotient.mk _ U,hU⟩

#print axioms cf31ARRTWOpenEllipsoid_act31
#print axioms cf31ARRTWOpenOrbitEllipsoid_mk31
#print axioms cf31ARRTWOpenOrbitEllipsoid_range31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
