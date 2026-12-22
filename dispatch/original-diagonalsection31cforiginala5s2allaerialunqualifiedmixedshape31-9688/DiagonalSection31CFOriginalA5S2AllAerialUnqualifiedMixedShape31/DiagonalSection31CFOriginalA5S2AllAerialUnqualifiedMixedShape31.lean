import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawSmooth31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientMixedRadiusGerm31
import Batteries.Tactic.OpenPrivate

/-! Joint original no-Clean mixed-coordinate smoothing on the
positive moments of the same 3051 insertion carrier. Each normalized
output uses exactly the arithmetic mean and Euclidean retained norm
of the original doubled labels. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped BigOperators Classical

open private cf31A5AmbientScalarSum_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientMixedRadiusGerm31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)
variable (S : CF31ARRTWRetainedSubset31 b m)

theorem cf31A5AllAerialUnqualifiedMixedMoment_contDiff31 {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F =>
      cf31ARRTWClusterMoment31 S.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z)) := by
  let v (i : CFDoubleLabels31 b m) (z : CF31A5PositiveAmbient31 F) :=
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z i
  let a (z : CF31A5PositiveAmbient31 F) := cf31ARRTWClusterCenter31 S.val (fun i => v i z)
  have hv (i : CFDoubleLabels31 b m) : ContDiff ℝ k (v i) :=
    cf31A5OriginalUnqualifiedRawDoubled_contDiff31 F ha hAll i
  have h₁ := (cf31A5AmbientScalarSum_contDiff31 F S.val (fun i z => (v i z).1)
    (fun i _ => (hv i).fst)).div_const (S.val.card : ℝ)
  have h₂ := (cf31A5AmbientScalarSum_contDiff31 F S.val (fun i z => (v i z).2)
    (fun i _ => (hv i).snd)).div_const (S.val.card : ℝ)
  have hc : ContDiff ℝ k a := h₁.prodMk h₂
  have hd (i : CFDoubleLabels31 b m) (_hi : i ∈ S.val) :
      ContDiff ℝ k (fun z => ((v i z-a z).1)^2 + ((v i z-a z).2)^2) := by
    have e := (hv i).sub hc
    simpa only [pow_two] using (e.fst.mul e.fst).add (e.snd.mul e.snd)
  exact cf31A5AmbientScalarSum_contDiff31 F S.val
    (fun i z => ((v i z-a z).1)^2 + ((v i z-a z).2)^2) hd

abbrev cf31A5AllAerialUnqualifiedMixedPositiveMoment31 : Set (CF31A5PositiveAmbient31 F) :=
  {z | 0 < cf31ARRTWClusterMoment31 S.val
    (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z)}

theorem cf31A5AllAerialUnqualifiedMixedPositiveMoment_isOpen31 :
    IsOpen (cf31A5AllAerialUnqualifiedMixedPositiveMoment31 F ha hAll S) :=
  isOpen_Ioi.preimage
    (cf31A5AllAerialUnqualifiedMixedMoment_contDiff31 (k:=1) F ha hAll S).continuous

theorem cf31A5AllAerialUnqualifiedMixedCenter_contDiff31 {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F => cf31ARRTWClusterCenter31 S.val
      (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z)) := by
  let v (i : CFDoubleLabels31 b m) (z : CF31A5PositiveAmbient31 F) :=
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z i
  have hv (i : CFDoubleLabels31 b m) : ContDiff ℝ k (v i) :=
    cf31A5OriginalUnqualifiedRawDoubled_contDiff31 F ha hAll i
  have hA := (cf31A5AmbientScalarSum_contDiff31 F S.val (fun i z => (v i z).1)
    (fun i _ => (hv i).fst)).div_const (S.val.card : ℝ)
  have hB := (cf31A5AmbientScalarSum_contDiff31 F S.val (fun i z => (v i z).2)
    (fun i _ => (hv i).snd)).div_const (S.val.card : ℝ)
  exact hA.prodMk hB

theorem cf31A5AllAerialUnqualifiedMixedNumerator_contDiff31 {k : WithTop ℕ∞} (j : ↥S.val) :
    ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F =>
      cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z j.val -
        cf31ARRTWClusterCenter31 S.val
          (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z)) :=
  (cf31A5OriginalUnqualifiedRawDoubled_contDiff31 F ha hAll j.val).sub
    (cf31A5AllAerialUnqualifiedMixedCenter_contDiff31 F ha hAll S)

theorem cf31A5AllAerialUnqualifiedMixedShape_contDiffOn31 {k : WithTop ℕ∞} (j : ↥S.val) :
    ContDiffOn ℝ k (fun z : CF31A5PositiveAmbient31 F =>
      cf31ARRTWClusterShape31 S.val
        (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z) j.val)
      (cf31A5AllAerialUnqualifiedMixedPositiveMoment31 F ha hAll S) := by
  let O := cf31A5AllAerialUnqualifiedMixedPositiveMoment31 F ha hAll S
  let v := cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll
  let w (z : CF31A5PositiveAmbient31 F) := v z j.val - cf31ARRTWClusterCenter31 S.val (v z)
  let M (z : CF31A5PositiveAmbient31 F) := cf31ARRTWClusterMoment31 S.val (v z)
  let R (z : CF31A5PositiveAmbient31 F) := cf31ARRTWClusterRadius31 S.val (v z)
  have hp (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) : 0 < M z := hz
  have hM : ContDiff ℝ k M := cf31A5AllAerialUnqualifiedMixedMoment_contDiff31 F ha hAll S
  have hR : ContDiffOn ℝ k R O := hM.contDiffOn.sqrt (fun z hz => (hp z hz).ne')
  have hne (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) : R z ≠ 0 :=
    (Real.sqrt_pos.mpr (hp z hz)).ne'
  have hw : ContDiffOn ℝ k w O :=
    (cf31A5AllAerialUnqualifiedMixedNumerator_contDiff31 F ha hAll S j).contDiffOn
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

theorem cf31A5AllAerialUnqualifiedMixedRadius_contDiffOn31 {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun z : CF31A5PositiveAmbient31 F =>
      cf31ARRTWClusterRadius31 S.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z))
      (cf31A5AllAerialUnqualifiedMixedPositiveMoment31 F ha hAll S) := by
  apply (cf31A5AllAerialUnqualifiedMixedMoment_contDiff31 F ha hAll S).contDiffOn.sqrt
  intro z hz
  exact (show 0 < cf31ARRTWClusterMoment31 S.val
    (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z) from hz).ne' 

#print axioms cf31A5AllAerialUnqualifiedMixedMoment_contDiff31
#print axioms cf31A5AllAerialUnqualifiedMixedPositiveMoment_isOpen31
#print axioms cf31A5AllAerialUnqualifiedMixedShape_contDiffOn31
#print axioms cf31A5AllAerialUnqualifiedMixedRadius_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
