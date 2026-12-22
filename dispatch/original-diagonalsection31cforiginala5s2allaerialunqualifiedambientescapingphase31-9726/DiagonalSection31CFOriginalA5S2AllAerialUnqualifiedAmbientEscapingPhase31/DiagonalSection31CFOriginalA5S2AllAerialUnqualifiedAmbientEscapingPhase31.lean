import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedAmbientCodimPhase31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEscapingPhase31

/-! On an ambient open neighborhood of the actual real face (not just
its positive-radius points), the no-Clean all-retained phase for a
departing arc equals the same ordinary raw phase. Both ordered pair
factors are forced to take their mixed branch by the actual exterior
target. Their center cancels and their positive normalization leaves
the ordered unit gap unchanged. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialUnqualifiedAmbientMixedPair_read31
    (p : CFDoubleOpenPair31 b m)
    (hs : ¬ ∀ i ∈ (cf31ARRTWPairSubset31 p).val, cf31A5AllAerialCollarClusterLabel31 F i)
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll)
    (hp : 0 < radius (cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z.val)) :
    cf31A5AllAerialUnqualifiedAmbientPairDirection31 F ha hAll p z.val =
      cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z.val) := by
  let S := cf31ARRTWPairSubset31 p
  let i := cf31ARRTWPairFirst31 p
  let j := cf31ARRTWPairSecond31 p
  let w := cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll z S
  let v := cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z.val
  let R := cf31ARRTWClusterRadius31 S.val v
  let c := cf31ARRTWClusterCenter31 S.val v
  have hm : 0 < cf31ARRTWClusterMoment31 S.val v :=
    Set.mem_iInter.mp z.property.2 (⟨S,hs⟩ : CF31A5AllAerialMixedRetained31 F)
  have hR : 0 < R := Real.sqrt_pos.mpr hm
  have hRead (a : ↥S.val) : w.val a = R⁻¹ • (v a.val - c) := by
    change cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z.val a = _
    have hsS : ¬ ∀ k ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F k := hs
    unfold cf31A5AllAerialUnqualifiedRetainedCoordinates31
    exact dif_neg hsS
  have hGap : cf31ARRTWPairGap31 p w =
      R⁻¹ • cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z.val := by
    change w.val i - w.val j =
      R⁻¹ • cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z.val
    rw [hRead i,hRead j,← smul_sub]
    apply congrArg (fun g : ℝ × ℝ => R⁻¹ • g)
    change (v p.val.1-c)-(v p.val.2-c) = v p.val.1-v p.val.2
    abel
  change cf31ARRTWPairDirection31 p w =
    cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll p z.val)
  rw [cf31ARRTWPairDirection_unit31,hGap]
  exact cf31UnitPhase_pos_smul R⁻¹ (inv_pos.mpr hR) _ hp

theorem cf31A5AllAerialUnqualifiedAmbientEscapingPhase_read31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll)
    (hz : z.val ∈ cf31A5OriginalUnqualifiedPairOpen31 F ha hAll e) :
    cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll e z.val =
      cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e z.val := by
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  have hT : cf31A5CodimTargetLabel31 e = .inr (.inr j.val) := by
    unfold cf31A5CodimTargetLabel31
    rw [he]
  have hMixed (p : CFDoubleOpenPair31 b m) (h : p.val.2 = .inr (.inr j.val)) :
      ¬ ∀ k ∈ (cf31ARRTWPairSubset31 p).val, cf31A5AllAerialCollarClusterLabel31 F k := by
    intro hall
    have hp := hall p.val.2 (cf31ARRTWPairSecond31 p).property
    rw [h] at hp
    exact j.property hp
  have hD := cf31A5AllAerialUnqualifiedAmbientMixedPair_read31 F ha hAll d (hMixed d hT) z hz.1
  have hR := cf31A5AllAerialUnqualifiedAmbientMixedPair_read31 F ha hAll r (hMixed r hT) z hz.2
  change cf31PhaseMul (cf31A5AllAerialUnqualifiedAmbientPairDirection31 F ha hAll d z.val)
    (bar (cf31A5AllAerialUnqualifiedAmbientPairDirection31 F ha hAll r z.val)) =
    cf31PhaseMul (cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll d z.val))
      (bar (cf31UnitPhase (cf31A5OriginalUnqualifiedPairGap31 F ha hAll r z.val)))
  rw [hD,hR]

#print axioms cf31A5AllAerialUnqualifiedAmbientMixedPair_read31
#print axioms cf31A5AllAerialUnqualifiedAmbientEscapingPhase_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
