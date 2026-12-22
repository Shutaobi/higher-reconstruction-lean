import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalRadiusPositive31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Batteries.Tactic.OpenPrivate

/-! Joint dependence on the actual inner first-aerial coordinates
of a wholly internal retained ellipsoid. No common outer scale
occurs in these raw inner points, moments or normalized output.
The genuine first-aerial admissibility ensures a positive inner
radius throughout the original inner open chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Topology Classical

open private cf31A5JointAerial_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (h : F.Clean) (ha : 0 < F.aerials.card)
variable (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
variable (hS : ∀ j ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F j)

abbrev CF31A5InnerAmbient31 := Chart ℝ (F.aerials.card-1) F.grounds.card

def cf31A5AllAerialAmbientInnerDoubled31 (z : CF31A5InnerAmbient31 F) (j : ↥S.val) : ℝ × ℝ :=
  match cf31A5AllAerialInternalLabel31 F ha hAll S hS j with
  | .inl i => aerial z i
  | .inr (.inl i) => bar (aerial z i)
  | .inr (.inr i) => (z (.inr i),0)

private theorem cf31A5AllAerialAmbientInnerDoubled_contDiff31 {k : WithTop ℕ∞}
    (j : ↥S.val) :
    ContDiff ℝ k (fun z : CF31A5InnerAmbient31 F =>
      cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z j) := by
  unfold cf31A5AllAerialAmbientInnerDoubled31
  rcases cf31A5AllAerialInternalLabel31 F ha hAll S hS j with i | (i | i)
  · exact cf31A5JointAerial_contDiff31 i
  · have e : ContDiff ℝ k (fun z : CF31A5InnerAmbient31 F => aerial z i) :=
      cf31A5JointAerial_contDiff31 i
    exact e.fst.prodMk e.snd.neg
  · exact (contDiff_apply ℝ ℝ (.inr i : Slot (F.aerials.card-1) F.grounds.card)).prodMk contDiff_const

private theorem cf31A5AllAerialAmbientInnerLabel_point31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card)
    (q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
    (match q with
      | .inl i => aerial x.val i
      | .inr (.inl i) => bar (aerial x.val i)
      | .inr (.inr i) => (x.val (.inr i),0)) =
      cf31DoubleOpenPoint (cf31A5AllAerialInternalFactorConfig31 F h ha
        (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x)) q := by
  let B := cfRealNearInner31 F h
  rcases q with i | (i | i)
  · exact (cf31A5PositiveFactorChart_point31 B ha x (.inl i)).symm
  · exact congrArg bar (cf31A5PositiveFactorChart_point31 B ha x (.inl i)).symm
  · have e := cf31A5PositiveFactorChart_point31 B ha x (.inr i)
    change cfRealFactorPoint31 B (cf31A5PositiveFactorChart31 B ha x) (.inr i) =
      (x.val (.inr i),0) at e
    have e₁ := congrArg (fun z : ℝ × ℝ => z.1) e
    exact Prod.ext e₁.symm rfl

include h in
theorem cf31A5AllAerialAmbientInnerDoubled_actual31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (j : ↥S.val) :
    cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS x.val j =
      cf31A5AllAerialInternalDoublePoint31 F h
        (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x) hAll S hS j :=
  (cf31A5AllAerialAmbientInnerLabel_point31 F h ha x
    (cf31A5AllAerialInternalLabel31 F ha hAll S hS j)).trans
    (cf31A5AllAerialInternalDoublePoint_factorRead31 F h ha
      (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x) hAll S hS j).symm

private theorem cf31A5InnerAmbientSum_contDiff31 {k : WithTop ℕ∞}
    {J : Type*} (T : Finset J) (f : J → CF31A5InnerAmbient31 F → ℝ)
    (hf : ∀ j ∈ T, ContDiff ℝ k (f j)) :
    ContDiff ℝ k (fun z => ∑ j ∈ T, f j z) := by
  classical
  revert hf
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using
      (contDiff_const : ContDiff ℝ k (fun _ : CF31A5InnerAmbient31 F => (0:ℝ)))
  | @insert j T hj ih =>
    intro hf
    have htail := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hj] using (hf j (Finset.mem_insert_self j T)).add htail

private theorem cf31A5AllAerialAmbientInnerMoments_contDiff31 {k : WithTop ℕ∞} :
    let v := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS
    let T : Finset ↥S.val := Finset.univ
    ContDiff ℝ k (fun z => cf31ARRTWClusterCenter31 T (v z)) ∧
      ContDiff ℝ k (fun z => cf31ARRTWClusterMoment31 T (v z)) := by
  intro v T
  let a (z : CF31A5InnerAmbient31 F) := cf31ARRTWClusterCenter31 T (v z)
  have hv (i : ↥S.val) : ContDiff ℝ k (fun z => v z i) :=
    cf31A5AllAerialAmbientInnerDoubled_contDiff31 F ha hAll S hS i
  have h₁ := (cf31A5InnerAmbientSum_contDiff31 F T (fun i z => (v z i).1)
    (fun i _ => (hv i).fst)).div_const (T.card : ℝ)
  have h₂ := (cf31A5InnerAmbientSum_contDiff31 F T (fun i z => (v z i).2)
    (fun i _ => (hv i).snd)).div_const (T.card : ℝ)
  have hc : ContDiff ℝ k a := h₁.prodMk h₂
  have hd (i : ↥S.val) (_hi : i ∈ T) :
      ContDiff ℝ k (fun z => ((v z i-a z).1)^2 + ((v z i-a z).2)^2) := by
    have e := (hv i).sub hc
    simpa only [pow_two] using (e.fst.mul e.fst).add (e.snd.mul e.snd)
  exact ⟨hc,cf31A5InnerAmbientSum_contDiff31 F T
    (fun i z => ((v z i-a z).1)^2 + ((v z i-a z).2)^2) hd⟩

include h in
theorem cf31A5AllAerialAmbientInnerEllipsoid_contDiffOn31 {k : WithTop ℕ∞} :
    let O := actualRealChartDomain31 (F.aerials.card-1) F.grounds.card
    let v := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS
    let T : Finset ↥S.val := Finset.univ
    (∀ z ∈ O, 0 < cf31ARRTWClusterRadius31 T (v z)) ∧
      ContDiffOn ℝ k (fun z => cf31ARRTWClusterRadius31 T (v z)) O ∧
      ∀ j : ↥S.val, ContDiffOn ℝ k (fun z => cf31ARRTWClusterShape31 T (v z) j) O := by
  intro O v T
  let a (z : CF31A5InnerAmbient31 F) := cf31ARRTWClusterCenter31 T (v z)
  let M (z : CF31A5InnerAmbient31 F) := cf31ARRTWClusterMoment31 T (v z)
  let R (z : CF31A5InnerAmbient31 F) := cf31ARRTWClusterRadius31 T (v z)
  have pos (z : CF31A5InnerAmbient31 F) (hz : z ∈ O) : 0 < R z := by
    let x : OpenChart ℝ (F.aerials.card-1) F.grounds.card := ⟨z,hz⟩
    have e : v z = cf31A5AllAerialInternalDoublePoint31 F h
        (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x) hAll S hS :=
      funext (cf31A5AllAerialAmbientInnerDoubled_actual31 F h ha hAll S hS x)
    change 0 < cf31ARRTWClusterRadius31 T (v z)
    rw [e]
    exact cf31A5AllAerialInternalFactorRadius_pos31 F h ha
      (cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x) hAll S hS
  have hn (z : CF31A5InnerAmbient31 F) (hz : z ∈ O) : R z ≠ 0 := (pos z hz).ne'
  have hm (z : CF31A5InnerAmbient31 F) (hz : z ∈ O) : M z ≠ 0 :=
    (Real.sqrt_pos.mp (pos z hz)).ne'
  have hA : ContDiff ℝ k a :=
    (cf31A5AllAerialAmbientInnerMoments_contDiff31 F ha hAll S hS).1
  have hM : ContDiff ℝ k M :=
    (cf31A5AllAerialAmbientInnerMoments_contDiff31 F ha hAll S hS).2
  have hR : ContDiffOn ℝ k R O := hM.contDiffOn.sqrt hm
  refine ⟨pos,hR,?_⟩
  intro i
  let w (z : CF31A5InnerAmbient31 F) := v z i - a z
  have hw : ContDiffOn ℝ k w O :=
    ((cf31A5AllAerialAmbientInnerDoubled_contDiff31 F ha hAll S hS i).sub hA).contDiffOn
  have eq : (fun z => cf31ARRTWClusterShape31 T (v z) i) =
      fun z => ((w z).1 / R z,(w z).2 / R z) := by
    funext z
    apply Prod.ext
    · change (R z)⁻¹*(w z).1 = (w z).1 / R z
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    · change (R z)⁻¹*(w z).2 = (w z).2 / R z
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  rw [eq]
  exact (hw.fst.fun_div hR hn).prodMk (hw.snd.fun_div hR hn)

#print axioms cf31A5AllAerialAmbientInnerDoubled_actual31
#print axioms cf31A5AllAerialAmbientInnerEllipsoid_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
