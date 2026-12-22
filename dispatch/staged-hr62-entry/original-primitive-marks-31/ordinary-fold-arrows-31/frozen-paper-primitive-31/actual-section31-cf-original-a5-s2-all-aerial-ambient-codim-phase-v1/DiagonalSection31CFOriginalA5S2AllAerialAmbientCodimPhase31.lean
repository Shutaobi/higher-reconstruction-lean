import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointEllipsoidProduct31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The literal original two-pair A.5 phase extended on the native
joint S₂ ambient coordinates. It is given by four values of the
actual retained family and the same constant denominator. No
new functional choice of a local phase and no order lowering. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialAmbientPairDirection31 (p : CFDoubleOpenPair31 b m)
    (z : CF31A5PositiveAmbient31 F) : ℝ × ℝ :=
  let S := cf31ARRTWPairSubset31 p
  let d := cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z (cf31ARRTWPairFirst31 p) -
    cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll S z (cf31ARRTWPairSecond31 p)
  (d.1 / Real.sqrt 2,d.2 / Real.sqrt 2)

private theorem cf31A5AllAerialAmbientPairDirection_contDiffOn31 {k : WithTop ℕ∞}
    (p : CFDoubleOpenPair31 b m) :
    ContDiffOn ℝ k (cf31A5AllAerialAmbientPairDirection31 F h ha y hAll p)
      (cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) := by
  have a := cf31A5AllAerialJointRetainedCoordinates_contDiffOn31 (k:=k) F h ha y hAll
    (cf31ARRTWPairSubset31 p) (cf31ARRTWPairFirst31 p)
  have b' := cf31A5AllAerialJointRetainedCoordinates_contDiffOn31 (k:=k) F h ha y hAll
    (cf31ARRTWPairSubset31 p) (cf31ARRTWPairSecond31 p)
  let d (z : CF31A5PositiveAmbient31 F) := cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll
      (cf31ARRTWPairSubset31 p) z (cf31ARRTWPairFirst31 p) -
    cf31A5AllAerialJointRetainedCoordinates31 F h ha y hAll
      (cf31ARRTWPairSubset31 p) z (cf31ARRTWPairSecond31 p)
  have hd : ContDiffOn ℝ k d (cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) := a.sub b'
  exact (hd.fst.div_const _).prodMk (hd.snd.div_const _)

def cf31A5AllAerialAmbientCodimPhase31 (e : ↥G.arcs) (z : CF31A5PositiveAmbient31 F) : ℝ × ℝ :=
  cf31PhaseMul
    (cf31A5AllAerialAmbientPairDirection31 F h ha y hAll (cf31A5CodimDirectPair31 e) z)
    (bar (cf31A5AllAerialAmbientPairDirection31 F h ha y hAll (cf31A5CodimReflectedPair31 e) z))

theorem cf31A5AllAerialAmbientCodimPhase_contDiffOn31 {k : WithTop ℕ∞} (e : ↥G.arcs) :
    ContDiffOn ℝ k (cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll e)
      (cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) := by
  have a := cf31A5AllAerialAmbientPairDirection_contDiffOn31 (k:=k) F h ha y hAll
    (cf31A5CodimDirectPair31 e)
  have c := cf31A5AllAerialAmbientPairDirection_contDiffOn31 (k:=k) F h ha y hAll
    (cf31A5CodimReflectedPair31 e)
  exact ((a.fst.mul c.fst).sub (a.snd.mul c.snd.neg)).prodMk
    ((a.snd.mul c.fst).add (a.fst.mul c.snd.neg))

theorem cf31A5AllAerialAmbientCodimPhase_read31 (e : ↥G.arcs)
    (z : cf31A5AllAerialMixedCommonOpen31 F h ha y hAll) :
    cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll e z.val =
      cf31ARRTWOriginalCodimPhase31 e (cf31A5AllAerialJointEllipsoidProduct31 F h ha y hAll z) := rfl

#print axioms cf31A5AllAerialAmbientCodimPhase_contDiffOn31
#print axioms cf31A5AllAerialAmbientCodimPhase_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
