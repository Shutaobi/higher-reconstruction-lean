import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The true mixed ellipsoid radius is a strictly positive smooth
denominator near the same original zero-normal configuration,
jointly in all inner chart coordinates and the normal scale. The
outer two-ground factor is fixed. No compact chart is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Topology Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))

private theorem cf31A5AmbientScalarSum_contDiff31 {k : WithTop ℕ∞}
    {J : Type*} (S : Finset J) (f : J → CF31A5PositiveAmbient31 F → ℝ)
    (hf : ∀ j ∈ S, ContDiff ℝ k (f j)) :
    ContDiff ℝ k (fun z => ∑ j ∈ S, f j z) := by
  classical
  revert hf
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using
      (contDiff_const : ContDiff ℝ k (fun _ : CF31A5PositiveAmbient31 F => (0:ℝ)))
  | @insert j S hj ih =>
    intro hf
    have htail := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hj] using (hf j (Finset.mem_insert_self j S)).add htail

theorem cf31A5AllAerialAmbientMixedMoment_contDiff31 {k : WithTop ℕ∞}
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m) :
    ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F =>
      cf31ARRTWClusterMoment31 S.val (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)) := by
  let v (i : CFDoubleLabels31 b m) (z : CF31A5PositiveAmbient31 F) :=
    cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z i
  let a (z : CF31A5PositiveAmbient31 F) := cf31ARRTWClusterCenter31 S.val (fun i => v i z)
  have hv (i : CFDoubleLabels31 b m) : ContDiff ℝ k (v i) :=
    cf31A5AllAerialAmbientRawDoubled_contDiff31 F h ha y hAll i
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

theorem cf31A5AllAerialAmbientMixedRadius_germ31 {k : WithTop ℕ∞}
    (hAll : F.aerials = Finset.univ) (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card)
    (S : CF31ARRTWRetainedSubset31 b m) (i : ↥S.val)
    (hi : cf31A5AllAerialCollarClusterLabel31 F i.val)
    (j : {k : Fin m // k ∉ F.grounds}) (hj : .inr (.inr j.val) ∈ S.val) :
    let R : CF31A5PositiveAmbient31 F → ℝ := fun z =>
      cf31ARRTWClusterRadius31 S.val (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)
    ∃ O : Set (CF31A5PositiveAmbient31 F), IsOpen O ∧ (x.val,0) ∈ O ∧
      (∀ z ∈ O, 0 < R z) ∧ ContDiffOn ℝ k R O := by
  intro R
  let z₀ : CF31A5PositiveAmbient31 F := (x.val,0)
  let X := cf31A5PositiveFactorChart31 (cfRealNearInner31 F h) ha x
  let M (z : CF31A5PositiveAmbient31 F) :=
    cf31ARRTWClusterMoment31 S.val (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z)
  have hr : (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z₀) =
      cf31A5AllAerialRawDoubledCollar31 F h X y 0 :=
    funext (cf31A5AllAerialAmbientRawDoubled_actual31 F h ha y hAll x 0)
  have hR₀ : 0 < R z₀ := by
    change 0 < cf31ARRTWClusterRadius31 S.val
      (cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z₀)
    rw [hr]
    exact cf31A5AllAerialRawDoubledCollar_zeroMixedRadius31 F h X y hAll S i hi j hj
  have hm₀ : 0 < M z₀ := Real.sqrt_pos.mp hR₀
  have hM : ContDiff ℝ k M := cf31A5AllAerialAmbientMixedMoment_contDiff31 F h ha y hAll S
  let O := M ⁻¹' Set.Ioi (0:ℝ)
  have hO : IsOpen O := isOpen_Ioi.preimage hM.continuous
  have hp (z : CF31A5PositiveAmbient31 F) (hz : z ∈ O) : 0 < M z := hz
  refine ⟨O,hO,hm₀,fun z hz => Real.sqrt_pos.mpr (hp z hz),?_⟩
  change ContDiffOn ℝ k (fun z => Real.sqrt (M z)) O
  exact hM.contDiffOn.sqrt (fun z hz => (hp z hz).ne')

#print axioms cf31A5AllAerialAmbientMixedMoment_contDiff31
#print axioms cf31A5AllAerialAmbientMixedRadius_germ31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
