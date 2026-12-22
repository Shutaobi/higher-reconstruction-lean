import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedGraftFactor31
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Coordinatewise ambient C¹ reads of the full retained factor from
the actual affine graft paths. On the strictly inward locus the given
paths must evaluate to the same labelled raw representatives. At the
center two separating leaves suffice; no positivity of a collapsed
prefix or injectivity of a limiting whole cluster is required. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open scoped BigOperators
variable {b n : ℕ}

private theorem cf31C1FiniteScalarSum31 {J : Type*} {N : Set (Chart ℝ b n)}
    (S : Finset J) (f : J → Chart ℝ b n → ℝ)
    (h : ∀ j ∈ S, ContDiffOn ℝ 1 (f j) N) :
    ContDiffOn ℝ 1 (fun y => ∑ j ∈ S, f j y) N := by
  classical
  revert h
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : Chart ℝ b n => (0:ℝ)) N)
  | @insert j S hj ih =>
    intro h
    have ht := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    simpa only [Finset.sum_insert hj] using
      (h j (Finset.mem_insert_self j S)).add ht

private theorem cf31ARRTWOriginalFactorRadiusSqrt31 (B : CF31ARRTWRetainedSubset31 b n)
    (p : CFDoubleLabels31 b n → Chart ℝ b n → ℝ × ℝ) (N : Set (Chart ℝ b n))
    (hp : ∀ i ∈ B.val, ContDiffOn ℝ 1 (p i) N) :
    let m : Chart ℝ b n → ℝ := fun y => cf31ARRTWClusterMoment31 B.val (fun i => p i y)
    let a : Chart ℝ b n → ℝ × ℝ := fun y => cf31ARRTWClusterCenter31 B.val (fun i => p i y)
    ContDiffOn ℝ 1 a N ∧ ContDiffOn ℝ 1 m N := by
  intro m a
  have t₁ := (cf31C1FiniteScalarSum31 B.val (fun i y => (p i y).1)
    (fun i hi => (hp i hi).fst)).div_const (B.val.card : ℝ)
  have t₂ := (cf31C1FiniteScalarSum31 B.val (fun i y => (p i y).2)
    (fun i hi => (hp i hi).snd)).div_const (B.val.card : ℝ)
  have ha : ContDiffOn ℝ 1 a N := t₁.prodMk t₂
  have hm (i : CFDoubleLabels31 b n) (hi : i ∈ B.val) :
      ContDiffOn ℝ 1 (fun y =>
        ((p i y-a y).1)^2+((p i y-a y).2)^2) N := by
    have q := (hp i hi).sub ha
    have hx := q.fst
    have hz := q.snd
    simpa only [pow_two] using (hx.mul hx).add (hz.mul hz)
  exact ⟨ha,cf31C1FiniteScalarSum31 B.val
    (fun i y => ((p i y-a y).1)^2+((p i y-a y).2)^2) hm⟩

/-- Smoothness belongs to the same normalized leaf tuple; the strictly
inward affine read is checked separately. -/
private theorem cf31ARRTWRetainedScalarNormalize_contDiff31
    {N : Set (Chart ℝ b n)} (P : Chart ℝ b n → ℝ × ℝ)
    (M : Chart ℝ b n → ℝ) (hP : ContDiffOn ℝ 1 P N)
    (hM : ContDiffOn ℝ 1 M N) (hpos : ∀ y ∈ N, 0 < M y) :
    ContDiffOn ℝ 1 (fun y => (Real.sqrt (M y))⁻¹ • P y) N := by
  have hS : ContDiffOn ℝ 1 (fun y => Real.sqrt (M y)) N :=
    hM.sqrt (fun y hy => (hpos y hy).ne')
  have hn (y : Chart ℝ b n) (hy : y ∈ N) : Real.sqrt (M y) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos y hy)).ne'
  have eq : (fun y => (Real.sqrt (M y))⁻¹ • P y) =
      fun y => ((P y).1 / Real.sqrt (M y), (P y).2 / Real.sqrt (M y)) := by
    funext y
    apply Prod.ext
    · change (Real.sqrt (M y))⁻¹ * (P y).1 = (P y).1 / Real.sqrt (M y)
      rw [div_eq_mul_inv, mul_comm]
    · change (Real.sqrt (M y))⁻¹ * (P y).2 = (P y).2 / Real.sqrt (M y)
      rw [div_eq_mul_inv, mul_comm]
  rw [eq]
  exact (hP.fst.fun_div hS hn).prodMk (hP.snd.fun_div hS hn)

private theorem cf31ARRTWRetainedGraftStrictShape31
    (B : CF31ARRTWRetainedSubset31 b n) (U : CFConfPlus31 ℝ b n)
    (common : List CF31MagnifyingStep) (hc : ∀ a ∈ common, 0 < a.2)
    (T : CFDoubleLabels31 b n → List CF31MagnifyingStep)
    (hT : ∀ i ∈ B.val, cf31DoubleOpenPoint U i = cf31GraftPath (common ++ T i) 0)
    (q : ↥B.val) :
    cf31ARRTWClusterShape31 B.val (fun i => cf31GraftPath (T i) 0) q.val =
      (cf31ARRTWOpenEllipsoid31 U B).val q :=
  (cf31ARRTWOpenEllipsoid_ofGraftPrefix31 U B common hc T hT q).symm

/-- All original retained-factor positions admit smooth coordinate
extensions on the same open neighborhood; they remain in exactly
their original shape factor on the strict representative set. -/
theorem cf31ARRTWRetainedGraftFactor_germ31 (B : CF31ARRTWRetainedSubset31 b n)
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (h₀ : y₀ ∈ N)
    (branch : CFDoubleLabels31 b n →
      List ((Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ)))
    (hb : ∀ i ∈ B.val, ∀ a ∈ branch i, ContDiffOn ℝ 1 a.1 N ∧ ContDiffOn ℝ 1 a.2 N)
    (i j : ↥B.val)
    (hne : cf31GraftPath ((branch i.val).map (fun a => (a.1 y₀,a.2 y₀))) 0 ≠
      cf31GraftPath ((branch j.val).map (fun a => (a.1 y₀,a.2 y₀))) 0) :
    let p : CFDoubleLabels31 b n → Chart ℝ b n → ℝ × ℝ :=
      fun i y => cf31GraftPath ((branch i).map (fun a => (a.1 y,a.2 y))) 0
    let f : ↥B.val → Chart ℝ b n → ℝ × ℝ :=
      fun q y => cf31ARRTWClusterShape31 B.val (fun i => p i y) q.val
    ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      (∀ q, ContDiffOn ℝ 1 (f q) O) ∧
      ∀ (y : Chart ℝ b n), y ∈ O →
        ∀ (U : CFConfPlus31 ℝ b n) (common : List CF31MagnifyingStep),
        (∀ a ∈ common, 0 < a.2) →
        (∀ t ∈ B.val, cf31DoubleOpenPoint U t =
          cf31GraftPath (common ++ (branch t).map (fun a => (a.1 y,a.2 y))) 0) →
        ∀ q : ↥B.val, f q y = (cf31ARRTWOpenEllipsoid31 U B).val q := by
  intro p f
  have hp (t : CFDoubleLabels31 b n) (ht : t ∈ B.val) : ContDiffOn ℝ 1 (p t) N :=
    cf31GraftPath_contDiffOn31 (branch t) (hb t ht)
  let m : Chart ℝ b n → ℝ := fun y => cf31ARRTWClusterMoment31 B.val (fun i => p i y)
  let a : Chart ℝ b n → ℝ × ℝ := fun y => cf31ARRTWClusterCenter31 B.val (fun i => p i y)
  have hAm : ContDiffOn ℝ 1 a N ∧ ContDiffOn ℝ 1 m N :=
    cf31ARRTWOriginalFactorRadiusSqrt31 B p N hp
  have hm₀ : 0 < m y₀ := Real.sqrt_pos.mp
    (cf31ARRTWLeafClusterRadius_pos31 B (fun t => p t y₀) i j hne)
  let O : Set (Chart ℝ b n) := N ∩ m ⁻¹' Set.Ioi 0
  have hO : IsOpen O := hAm.2.continuousOn.isOpen_inter_preimage hN isOpen_Ioi
  have hsub : O ⊆ N := Set.inter_subset_left
  have hmp (y : Chart ℝ b n) (hy : y ∈ O) : 0 < m y := hy.2
  refine ⟨O,hO,⟨h₀,hm₀⟩,hsub,?_,?_⟩
  · intro q
    exact cf31ARRTWRetainedScalarNormalize_contDiff31 (fun y => p q.val y-a y) m
      (((hp q.val q.property).mono hsub).sub (hAm.1.mono hsub)) (hAm.2.mono hsub) hmp
  · intro y _ U common hc hu q
    let T : CFDoubleLabels31 b n → List CF31MagnifyingStep :=
      fun t => (branch t).map (fun a => (a.1 y,a.2 y))
    exact cf31ARRTWRetainedGraftStrictShape31 B U common hc T hu q

#print axioms cf31ARRTWRetainedGraftFactor_germ31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
