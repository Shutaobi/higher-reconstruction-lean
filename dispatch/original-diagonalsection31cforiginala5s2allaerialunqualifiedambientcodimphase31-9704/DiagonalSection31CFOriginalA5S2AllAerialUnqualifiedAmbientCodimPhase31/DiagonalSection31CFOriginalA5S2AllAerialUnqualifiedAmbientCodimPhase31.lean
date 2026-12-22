import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEllipsoidProduct31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! C^k representatives of every original codimension-graph angle
on the actual all-aerial/two-ground S₂ collar with no Clean hypothesis.
They use exactly the actual retained evaluations in the original
ordered direct and reflected two-label factors. The formula does not
choose an angle branch or presume that all arcs stay in the cluster. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialUnqualifiedAmbientPairDirection31 (p : CFDoubleOpenPair31 b m)
    (z : CF31A5PositiveAmbient31 F) : ℝ × ℝ :=
  let S := cf31ARRTWPairSubset31 p
  let d := cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z (cf31ARRTWPairFirst31 p) -
    cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z (cf31ARRTWPairSecond31 p)
  (d.1 / Real.sqrt 2,d.2 / Real.sqrt 2)

private theorem cf31A5AllAerialUnqualifiedAmbientPairDirection_contDiffOn31 {k : WithTop ℕ∞}
    (p : CFDoubleOpenPair31 b m) :
    ContDiffOn ℝ k (cf31A5AllAerialUnqualifiedAmbientPairDirection31 F ha hAll p)
      (cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) := by
  let S := cf31ARRTWPairSubset31 p
  have a := cf31A5AllAerialUnqualifiedRetainedCoordinates_contDiffOn31 (k:=k) F ha hAll S
    (cf31ARRTWPairFirst31 p)
  have b' := cf31A5AllAerialUnqualifiedRetainedCoordinates_contDiffOn31 (k:=k) F ha hAll S
    (cf31ARRTWPairSecond31 p)
  let d (z : CF31A5PositiveAmbient31 F) :=
    cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z (cf31ARRTWPairFirst31 p) -
    cf31A5AllAerialUnqualifiedRetainedCoordinates31 F ha hAll S z (cf31ARRTWPairSecond31 p)
  have hd : ContDiffOn ℝ k d (cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) := a.sub b'
  exact (hd.fst.div_const _).prodMk (hd.snd.div_const _)

def cf31A5AllAerialUnqualifiedAmbientCodimPhase31
    (e : ↥G.arcs) (z : CF31A5PositiveAmbient31 F) : ℝ × ℝ :=
  cf31PhaseMul
    (cf31A5AllAerialUnqualifiedAmbientPairDirection31 F ha hAll (cf31A5CodimDirectPair31 e) z)
    (bar (cf31A5AllAerialUnqualifiedAmbientPairDirection31 F ha hAll (cf31A5CodimReflectedPair31 e) z))

theorem cf31A5AllAerialUnqualifiedAmbientCodimPhase_contDiffOn31 {k : WithTop ℕ∞}
    (e : ↥G.arcs) :
    ContDiffOn ℝ k (cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll e)
      (cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) := by
  have d := cf31A5AllAerialUnqualifiedAmbientPairDirection_contDiffOn31 (k:=k) F ha hAll
    (cf31A5CodimDirectPair31 e)
  have r := cf31A5AllAerialUnqualifiedAmbientPairDirection_contDiffOn31 (k:=k) F ha hAll
    (cf31A5CodimReflectedPair31 e)
  exact ((d.fst.mul r.fst).sub (d.snd.mul r.snd.neg)).prodMk
    ((d.snd.mul r.fst).add (d.fst.mul r.snd.neg))

theorem cf31A5AllAerialUnqualifiedAmbientCodimPhase_read31 (e : ↥G.arcs)
    (z : cf31A5AllAerialUnqualifiedCommonOpen31 F ha hAll) :
    cf31A5AllAerialUnqualifiedAmbientCodimPhase31 F ha hAll e z.val =
      cf31ARRTWOriginalCodimPhase31 e (cf31A5AllAerialUnqualifiedEllipsoidProduct31 F ha hAll z) := rfl

#print axioms cf31A5AllAerialUnqualifiedAmbientCodimPhase_contDiffOn31
#print axioms cf31A5AllAerialUnqualifiedAmbientCodimPhase_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
