import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientCodimPhase31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialCleanDecodedPoints31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialCleanCodimInternal31
import Mathlib.Tactic.Abel

/-! On the original clean all-aerial S₂ face, a retained two-label
direction is exactly the phase of its actual inner raw gap. This
uses its own positive scale before or at collapse of the ambient
normal variable. The two directions give the printed harmonic
phase on the same old decoded inner arc, with no new graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialInternalPair_innerDirection31
    (p : CFDoubleOpenPair31 b m)
    (hS : ∀ j ∈ (cf31ARRTWPairSubset31 p).val, cf31A5AllAerialCollarClusterLabel31 F j)
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    let v := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll (cf31ARRTWPairSubset31 p) hS z.val.1
    let d := v (cf31ARRTWPairFirst31 p) - v (cf31ARRTWPairSecond31 p)
    0 < radius d →
      cf31A5AllAerialAmbientPairDirection31 F h ha y hAll p z.val = cf31UnitPhase d := by
  intro v d hd
  let S := cf31ARRTWPairSubset31 p
  let i := cf31ARRTWPairFirst31 p
  let j := cf31ARRTWPairSecond31 p
  let W := cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z S
  let C := cf31ARRTWClusterCenter31 (Finset.univ : Finset ↥S.val) v
  let R := cf31ARRTWClusterRadius31 (Finset.univ : Finset ↥S.val) v
  have hR : 0 < R :=
    (cf31A5AllAerialAmbientInnerEllipsoid_contDiffOn31 (k:=1) F h ha hAll S hS).1
      z.val.1 (cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property)
  have read (a : ↥S.val) : W.val a = R⁻¹ • (v a-C) := by
    change (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z S).val a = _
    rw [cf31A5AllAerialJointEllipsoidProduct_at31]
    simp only [cf31A5AllAerialJointRetainedCoordinates31,dif_pos hS]
    rfl
  have hGap : cf31ARRTWPairGap31 p W = R⁻¹ • d := by
    change W.val i - W.val j = _
    rw [read i,read j,← smul_sub]
    apply congrArg (fun w : ℝ × ℝ => R⁻¹ • w)
    change (v i-C) - (v j-C) = v i-v j
    abel
  change cf31ARRTWPairDirection31 p W = cf31UnitPhase d
  rw [cf31ARRTWPairDirection_unit31,hGap]
  exact cf31UnitPhase_pos_smul R⁻¹ (inv_pos.mpr hR) d hd

theorem cf31A5AllAerialCleanCodimPhase_innerRead31 (e : ↥G.arcs)
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    let a := cf31A5AllAerialOriginalInnerArcDecoded31 F h ha hAll e
    cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll e z.val =
      cf31PrintedOrderedPairPhase31 z.val.1 a.1 a.2 := by
  intro a
  let P := cf31A5CodimDirectPair31 e
  let Q := cf31A5CodimReflectedPair31 e
  obtain ⟨hp,hq⟩ := cf31A5AllAerialCleanCodimPairs_inside31 F h hAll e
  let p := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll (cf31ARRTWPairSubset31 P) hp z.val.1
  let q := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll (cf31ARRTWPairSubset31 Q) hq z.val.1
  have hp₁ : p (cf31ARRTWPairFirst31 P) = aerial z.val.1 a.1 :=
    cf31A5AllAerialOriginalInnerDirectSource_read31 F h ha hAll e _ hp _ rfl _
  have hp₂ : p (cf31ARRTWPairSecond31 P) = point z.val.1 a.2 :=
    cf31A5AllAerialOriginalInnerTargetLabel_read31 F h ha hAll e _ hp _ rfl _
  have hq₁ : q (cf31ARRTWPairFirst31 Q) = bar (aerial z.val.1 a.1) :=
    cf31A5AllAerialOriginalInnerReflectedSource_read31 F h ha hAll e _ hq _ rfl _
  have hq₂ : q (cf31ARRTWPairSecond31 Q) = point z.val.1 a.2 :=
    cf31A5AllAerialOriginalInnerTargetLabel_read31 F h ha hAll e _ hq _ rfl _
  let x : OpenChart ℝ (F.aerials.card-1) F.grounds.card :=
    ⟨z.val.1,cf31A5AllAerialMixedCommonOpen_innerMem31 F h ha y hAll z.val z.property⟩
  obtain ⟨rd,rr⟩ := cf31PrintedOrderedPair_radii31 x a.1 a.2
    (cf31A5AllAerialOriginalInnerArcDecoded_proper31 F h ha hAll e)
  have hd : 0 < radius (p (cf31ARRTWPairFirst31 P)-p (cf31ARRTWPairSecond31 P)) := by
    rw [hp₁,hp₂]
    exact rd
  have hr : 0 < radius (q (cf31ARRTWPairFirst31 Q)-q (cf31ARRTWPairSecond31 Q)) := by
    rw [hq₁,hq₂]
    exact rr
  have ed := cf31A5AllAerialInternalPair_innerDirection31 F h ha y hAll P hp z hd
  have er := cf31A5AllAerialInternalPair_innerDirection31 F h ha y hAll Q hq z hr
  change cf31A5AllAerialAmbientPairDirection31 F h ha y hAll P z.val =
    cf31UnitPhase (p (cf31ARRTWPairFirst31 P)-p (cf31ARRTWPairSecond31 P)) at ed
  change cf31A5AllAerialAmbientPairDirection31 F h ha y hAll Q z.val =
    cf31UnitPhase (q (cf31ARRTWPairFirst31 Q)-q (cf31ARRTWPairSecond31 Q)) at er
  change cf31PhaseMul (cf31A5AllAerialAmbientPairDirection31 F h ha y hAll P z.val)
    (bar (cf31A5AllAerialAmbientPairDirection31 F h ha y hAll Q z.val)) = _
  rw [ed,er,hp₁,hp₂,hq₁,hq₂]
  rfl

#print axioms cf31A5AllAerialInternalPair_innerDirection31
#print axioms cf31A5AllAerialCleanCodimPhase_innerRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
