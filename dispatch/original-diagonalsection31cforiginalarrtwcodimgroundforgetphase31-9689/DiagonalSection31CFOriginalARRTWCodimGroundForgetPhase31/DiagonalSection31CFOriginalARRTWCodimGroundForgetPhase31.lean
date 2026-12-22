import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairDirectionRestrict31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimGroundForget31

/-! The harmonic phase on the actual codimension arc is exactly the
reduced (upper, real) phase at the original labelled closure projection.
The direct and reflected slots are preserved in their original order.
This comparison does not assert differentiability of the projection. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open FaceCensus

private def cf31ARRTWReducedGroundDirect31 : CFDoubleOpenPair31 0 1 :=
  ⟨(.inl 0,.inr (.inr 0)),by decide⟩

private def cf31ARRTWReducedGroundReflected31 : CFDoubleOpenPair31 0 1 :=
  ⟨(.inr (.inl 0),.inr (.inr 0)),by decide⟩

def cf31ARRTWReducedGroundPhase31 (w : CF31ARRTWEllipsoidProduct31 0 1) : ℝ × ℝ :=
  let d := cf31ARRTWReducedGroundDirect31
  let r := cf31ARRTWReducedGroundReflected31
  cf31PhaseMul (cf31ARRTWPairDirection31 d (w (cf31ARRTWPairSubset31 d)))
    (bar (cf31ARRTWPairDirection31 r (w (cf31ARRTWPairSubset31 r))))

variable {b m : ℕ} {G : Codim b m}

theorem cf31ARRTWOriginalCodimPhase_groundForget31
    (e : ↥G.arcs) (j : Fin m) (h : e.val.2 = .inr j)
    (w : cf31ARRTWOpenEllipsoidClosure31 b m) :
    cf31ARRTWOriginalCodimPhase31 e w.val =
      cf31ARRTWReducedGroundPhase31 (cf31ARRTWCodimGroundForget31 e j w).val := by
  let σ := cf31ARRTWCodimGroundKeep31 e j
  let d := cf31ARRTWReducedGroundDirect31
  let r := cf31ARRTWReducedGroundReflected31
  let D := cf31A5CodimDirectPair31 e
  let R := cf31A5CodimReflectedPair31 e
  have ht := cf31ARRTWCodimGroundKeep_target31 e j h
  have hD : cf31ARRTWPairDirection31 d (cf31ARRTWEllipsoidProduct_restrict31 σ w.val
        (cf31ARRTWPairSubset31 d)) = cf31ARRTWPairDirection31 D (w.val (cf31ARRTWPairSubset31 D)) :=
    cf31ARRTWPairDirection_restrict31 σ d D rfl ht w.val
  have hR : cf31ARRTWPairDirection31 r (cf31ARRTWEllipsoidProduct_restrict31 σ w.val
        (cf31ARRTWPairSubset31 r)) = cf31ARRTWPairDirection31 R (w.val (cf31ARRTWPairSubset31 R)) :=
    cf31ARRTWPairDirection_restrict31 σ r R rfl ht w.val
  change cf31PhaseMul (cf31ARRTWPairDirection31 D (w.val (cf31ARRTWPairSubset31 D)))
    (bar (cf31ARRTWPairDirection31 R (w.val (cf31ARRTWPairSubset31 R)))) =
    cf31PhaseMul
      (cf31ARRTWPairDirection31 d (cf31ARRTWEllipsoidProduct_restrict31 σ w.val
        (cf31ARRTWPairSubset31 d)))
      (bar (cf31ARRTWPairDirection31 r (cf31ARRTWEllipsoidProduct_restrict31 σ w.val
        (cf31ARRTWPairSubset31 r))))
  rw [hD,hR]

#print axioms cf31ARRTWReducedGroundPhase31
#print axioms cf31ARRTWOriginalCodimPhase_groundForget31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
