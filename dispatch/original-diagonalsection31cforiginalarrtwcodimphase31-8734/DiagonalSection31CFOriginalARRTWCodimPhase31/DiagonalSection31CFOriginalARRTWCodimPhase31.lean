import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseLocal31
import HigherReconstruction.DiagonalSection31CFOriginalA5OrderedArcPhase31
import Batteries.Tactic.OpenPrivate

/-! The actual A.5 codimension-one graph arcs in the original ARRTW
all-subset product. Index by the frozen G.arcs, never pad to an A.8
Graph. The source is first in each pair; only the second pair uses
the reflected source, with the same original aerial or ground target. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open FaceCensus

open private harmonicPair_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31

variable {b n : ℕ} {G : Codim b n}

def cf31A5CodimTargetLabel31 (e : ↥G.arcs) : CFDoubleLabels31 b n :=
  match e.val.2 with
  | .inl i => .inl i
  | .inr j => .inr (.inr j)

def cf31A5CodimDirectPair31 (e : ↥G.arcs) : CFDoubleOpenPair31 b n :=
  ⟨(.inl e.val.1,cf31A5CodimTargetLabel31 e), by
    intro he
    cases h : e.val.2 with
    | inl i =>
      change Sum.inl e.val.1 = cf31A5CodimTargetLabel31 e at he
      unfold cf31A5CodimTargetLabel31 at he
      rw [h] at he
      exact (G.proper e.val e.property) (h.trans
        (congrArg (fun i => (Sum.inl i : Vertex b n)) (Sum.inl.inj he).symm))
    | inr j =>
      change Sum.inl e.val.1 = cf31A5CodimTargetLabel31 e at he
      unfold cf31A5CodimTargetLabel31 at he
      rw [h] at he
      cases he⟩

def cf31A5CodimReflectedPair31 (e : ↥G.arcs) : CFDoubleOpenPair31 b n :=
  ⟨(.inr (.inl e.val.1),cf31A5CodimTargetLabel31 e), by
    intro he
    cases h : e.val.2 with
    | inl i =>
      change Sum.inr (Sum.inl e.val.1) = cf31A5CodimTargetLabel31 e at he
      unfold cf31A5CodimTargetLabel31 at he
      rw [h] at he
      cases he
    | inr j =>
      change Sum.inr (Sum.inl e.val.1) = cf31A5CodimTargetLabel31 e at he
      unfold cf31A5CodimTargetLabel31 at he
      rw [h] at he
      have hz : (Sum.inl e.val.1 : Fin (b+1) ⊕ Fin n) = Sum.inr j := Sum.inr.inj he
      cases hz⟩

def cf31ARRTWOriginalCodimPhase31 (e : ↥G.arcs)
    (w : (S : CF31ARRTWRetainedSubset31 b n) → CF31ARRTWEllipsoid (↥S.val)) : ℝ × ℝ :=
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  cf31PhaseMul (cf31ARRTWPairDirection31 d (w (cf31ARRTWPairSubset31 d)))
    (bar (cf31ARRTWPairDirection31 r (w (cf31ARRTWPairSubset31 r))))

theorem cf31ARRTWOriginalCodimPhase_openRead31 (e : ↥G.arcs) (U : CFConfPlus31 ℝ b n) :
    cf31ARRTWOriginalCodimPhase31 e (cf31ARRTWOpenEllipsoid31 U) =
      cf31PrintedCodimArcPhase31 (cfNormalizeAffine31 U).val e := by
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  change cf31PhaseMul (cf31ARRTWPairDirection31 d (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 d)))
    (bar (cf31ARRTWPairDirection31 r (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWPairSubset31 r)))) = _
  rw [cf31ARRTWOpenPairDirection31,cf31ARRTWOpenPairDirection31]
  have hT : cf31DoubleOpenPoint U (cf31A5CodimTargetLabel31 e) = cf31ConfVertex U e.val.2 := by
    unfold cf31A5CodimTargetLabel31
    cases e.val.2 <;> rfl
  change cf31PhaseMul
    (cf31UnitPhase (U.air e.val.1 - cf31DoubleOpenPoint U (cf31A5CodimTargetLabel31 e)))
    (bar (cf31UnitPhase (bar (U.air e.val.1) - cf31DoubleOpenPoint U (cf31A5CodimTargetLabel31 e)))) = _
  rw [hT]
  let x := cfNormalizeAffine31 U
  let t : CFPositiveAffine31 ℝ := ⟨U.air 0,U.positive 0⟩
  have hr : cfRestoreAffine31 t x = U :=
    (cfOriginalConfigAffineEquiv31 (K:=ℝ) (b:=b) (m:=n)).symm_apply_apply U
  change cf31HarmonicPairPhase (U.air e.val.1) (cf31ConfVertex U e.val.2) =
    cf31HarmonicPairPhase (aerial x.val e.val.1) (point x.val e.val.2)
  conv_lhs => rw [← hr,cf31ConfVertex_restore]
  change cf31HarmonicPairPhase (cfAffinePoint31 t.val.1 t.val.2 (aerial x.val e.val.1))
    (cfAffinePoint31 t.val.1 t.val.2 (point x.val e.val.2)) = _
  obtain ⟨h₁,h₂⟩ := cf31PrintedCodimArc_radii31 x e
  exact harmonicPair_affine31 _ _ h₁ h₂ t.val.1 t.val.2 t.property

#print axioms cf31A5CodimDirectPair31
#print axioms cf31A5CodimReflectedPair31
#print axioms cf31ARRTWOriginalCodimPhase_openRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
