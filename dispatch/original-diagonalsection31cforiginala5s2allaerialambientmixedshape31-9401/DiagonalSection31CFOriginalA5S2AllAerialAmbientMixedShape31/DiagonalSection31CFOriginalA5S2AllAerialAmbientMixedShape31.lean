import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientMixedRadiusGerm31
import Batteries.Tactic.OpenPrivate

/-! The actual labelled normalized mixed coordinates on their own
positive-moment open set. The center is the average over the original
retained labels; the numerator is that same raw point minus that
center. The denominator is the original Euclidean radius, not a
different chart scale. No gap intersection or smooth corner atlas
is a prerequisite for this ambient computation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

open private cf31A5AmbientScalarSum_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientMixedRadiusGerm31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)

abbrev cf31A5AllAerialAmbientMixedPositiveMoment31 : Set (CF31A5PositiveAmbient31 F) :=
  {z | 0 < cf31ARRTWClusterMoment31 S.val
    (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)}

theorem cf31A5AllAerialAmbientMixedPositiveMoment_isOpen31 :
    IsOpen (cf31A5AllAerialAmbientMixedPositiveMoment31 F h ha y hAll S) :=
  isOpen_Ioi.preimage
    (cf31A5AllAerialAmbientMixedMoment_contDiff31 (k:=1) F h ha y hAll S).continuous

theorem cf31A5AllAerialAmbientMixedCenter_contDiff31 {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F => cf31ARRTWClusterCenter31 S.val
      (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)) := by
  let v (i : CFDoubleLabels31 b m) (z : CF31A5PositiveAmbient31 F) :=
    cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z i
  have hv (i : CFDoubleLabels31 b m) : ContDiff ℝ k (v i) :=
    cf31A5AllAerialAmbientRawDoubled_contDiff31 F h ha y hAll i
  have hA := (cf31A5AmbientScalarSum_contDiff31 F S.val (fun i z => (v i z).1)
    (fun i _ => (hv i).fst)).div_const (S.val.card : ℝ)
  have hB := (cf31A5AmbientScalarSum_contDiff31 F S.val (fun i z => (v i z).2)
    (fun i _ => (hv i).snd)).div_const (S.val.card : ℝ)
  exact hA.prodMk hB

theorem cf31A5AllAerialAmbientMixedNumerator_contDiff31 {k : WithTop ℕ∞} (j : ↥S.val) :
    ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F =>
      cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z j.val -
        cf31ARRTWClusterCenter31 S.val
          (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)) :=
  (cf31A5AllAerialAmbientRawDoubled_contDiff31 F h ha y hAll j.val).sub
    (cf31A5AllAerialAmbientMixedCenter_contDiff31 F h ha y hAll S)

theorem cf31A5AllAerialAmbientMixedShape_contDiffOn31 {k : WithTop ℕ∞} (j : ↥S.val) :
    ContDiffOn ℝ k (fun z : CF31A5PositiveAmbient31 F =>
      cf31ARRTWClusterShape31 S.val
        (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z) j.val)
      (cf31A5AllAerialAmbientMixedPositiveMoment31 F h ha y hAll S) := by
  let O := cf31A5AllAerialAmbientMixedPositiveMoment31 F h ha y hAll S
  let v := cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll
  let w (z : CF31A5PositiveAmbient31 F) := v z j.val - cf31ARRTWClusterCenter31 S.val (v z)
  let M (z : CF31A5PositiveAmbient31 F) := cf31ARRTWClusterMoment31 S.val (v z)
  let R (z : CF31A5PositiveAmbient31 F) := cf31ARRTWClusterRadius31 S.val (v z)
  have hp (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) : 0 < M z := hz
  have hM : ContDiff ℝ k M := cf31A5AllAerialAmbientMixedMoment_contDiff31 F h ha y hAll S
  have hR : ContDiffOn ℝ k R O := hM.contDiffOn.sqrt (fun z hz => (hp z hz).ne')
  have hne (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) : R z ≠ 0 :=
    (Real.sqrt_pos.mpr (hp z hz)).ne'
  have hw : ContDiffOn ℝ k w O :=
    (cf31A5AllAerialAmbientMixedNumerator_contDiff31 F h ha y hAll S j).contDiffOn
  have he : (fun z => cf31ARRTWClusterShape31 S.val (v z) j.val) =
      fun z => ((w z).1 / R z,(w z).2 / R z) := by
    funext z
    apply Prod.ext
    · change (R z)⁻¹*(w z).1 = (w z).1 / R z
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    · change (R z)⁻¹*(w z).2 = (w z).2 / R z
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  change ContDiffOn ℝ k (fun z => cf31ARRTWClusterShape31 S.val (v z) j.val) O
  rw [he]
  exact (hw.fst.fun_div hR hne).prodMk (hw.snd.fun_div hR hne)

#print axioms cf31A5AllAerialAmbientMixedPositiveMoment_isOpen31
#print axioms cf31A5AllAerialAmbientMixedCenter_contDiff31
#print axioms cf31A5AllAerialAmbientMixedNumerator_contDiff31
#print axioms cf31A5AllAerialAmbientMixedShape_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
