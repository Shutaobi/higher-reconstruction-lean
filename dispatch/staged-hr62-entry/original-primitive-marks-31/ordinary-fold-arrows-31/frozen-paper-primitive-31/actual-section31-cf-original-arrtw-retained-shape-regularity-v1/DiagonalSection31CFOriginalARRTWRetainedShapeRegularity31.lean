import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedGraftFactorGerm31

/-! Higher-order read of precisely the normalized retained factor from
the same graft data. Keep the original leaf multiplicities and moments.
The open positivity neighborhood is independent of the order, and a
two-leaf separation at the center proves its membership. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators
variable {b n : ℕ}

/-- The same finite affine chain is smooth to the order of the actual
chart's position and radius functions. -/
theorem cf31GraftPath_contDiffOnOrder31 {k : WithTop ℕ∞} {N : Set (Chart ℝ b n)}
    (L : List ((Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ)))
    (h : ∀ a ∈ L, ContDiffOn ℝ k a.1 N ∧ ContDiffOn ℝ k a.2 N) :
    ContDiffOn ℝ k (fun y => cf31GraftPath (L.map (fun a => (a.1 y,a.2 y))) 0) N := by
  revert h
  induction L with
  | nil =>
    intro _
    exact contDiffOn_const
  | cons a L ih =>
    intro h
    have hs := h a List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact hs.1.add (hs.2.smul ht)

private theorem cf31ARRTWOriginalFiniteScalarSumOrder31
    {k : WithTop ℕ∞} {J : Type*} {N : Set (Chart ℝ b n)}
    (S : Finset J) (f : J → Chart ℝ b n → ℝ)
    (h : ∀ j ∈ S, ContDiffOn ℝ k (f j) N) :
    ContDiffOn ℝ k (fun y => ∑ j ∈ S, f j y) N := by
  classical
  revert h
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using
      (contDiffOn_const : ContDiffOn ℝ k (fun _ : Chart ℝ b n => (0:ℝ)) N)
  | @insert j S hj ih =>
    intro h
    have ht := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    simpa only [Finset.sum_insert hj] using (h j (Finset.mem_insert_self j S)).add ht

theorem cf31ARRTWOriginalRetainedShape_contDiffOn31
    {k : WithTop ℕ∞} (B : CF31ARRTWRetainedSubset31 b n)
    (N : Set (Chart ℝ b n)) (hN : IsOpen N)
    (p : CFDoubleLabels31 b n → Chart ℝ b n → ℝ × ℝ)
    (hp : ∀ j ∈ B.val, ContDiffOn ℝ k (p j) N)
    (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (i j : ↥B.val) (hij : p i.val y₀ ≠ p j.val y₀) :
    ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      (∀ y ∈ O, 0 < cf31ARRTWClusterRadius31 B.val (fun t => p t y)) ∧
      ∀ t : ↥B.val, ContDiffOn ℝ k
        (fun y => cf31ARRTWClusterShape31 B.val (fun t => p t y) t.val) O := by
  let a (y : Chart ℝ b n) := cf31ARRTWClusterCenter31 B.val (fun t => p t y)
  let M (y : Chart ℝ b n) := cf31ARRTWClusterMoment31 B.val (fun t => p t y)
  have a₁ := (cf31ARRTWOriginalFiniteScalarSumOrder31 B.val (fun i y => (p i y).1)
    (fun i hi => (hp i hi).fst)).div_const (B.val.card : ℝ)
  have a₂ := (cf31ARRTWOriginalFiniteScalarSumOrder31 B.val (fun i y => (p i y).2)
    (fun i hi => (hp i hi).snd)).div_const (B.val.card : ℝ)
  have ha : ContDiffOn ℝ k a N := a₁.prodMk a₂
  have hq (q : CFDoubleLabels31 b n) (hq : q ∈ B.val) : ContDiffOn ℝ k
      (fun y => ((p q y-a y).1)^2+((p q y-a y).2)^2) N := by
    have h := (hp q hq).sub ha
    have h₁ := h.fst
    have h₂ := h.snd
    simpa only [pow_two] using (h₁.mul h₁).add (h₂.mul h₂)
  have hM : ContDiffOn ℝ k M N := cf31ARRTWOriginalFiniteScalarSumOrder31 B.val
    (fun q y => ((p q y-a y).1)^2+((p q y-a y).2)^2) hq
  have h0 : 0 < M y₀ := Real.sqrt_pos.mp
    (cf31ARRTWLeafClusterRadius_pos31 B (fun q => p q y₀) i j hij)
  let O : Set (Chart ℝ b n) := N ∩ M ⁻¹' Set.Ioi 0
  have hO : IsOpen O := hM.continuousOn.isOpen_inter_preimage hN isOpen_Ioi
  have hsub : O ⊆ N := Set.inter_subset_left
  have hpos (y : Chart ℝ b n) (hy : y ∈ O) : 0 < M y := hy.2
  have hs : ContDiffOn ℝ k (fun y => Real.sqrt (M y)) O :=
    (hM.mono hsub).sqrt (fun y hy => (hpos y hy).ne')
  have hn (y : Chart ℝ b n) (hy : y ∈ O) : Real.sqrt (M y) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos y hy)).ne'
  refine ⟨O,hO,⟨hy₀,h0⟩,hsub,fun y hy => Real.sqrt_pos.mpr (hpos y hy),?_⟩
  intro t
  let w (y : Chart ℝ b n) := p t.val y - a y
  have hw : ContDiffOn ℝ k w O := ((hp t.val t.property).sub ha).mono hsub
  have eq : (fun y => cf31ARRTWClusterShape31 B.val (fun q => p q y) t.val) =
      fun y => ((w y).1 / Real.sqrt (M y),(w y).2 / Real.sqrt (M y)) := by
    funext y
    apply Prod.ext
    · change (Real.sqrt (M y))⁻¹ * (w y).1 = (w y).1 / Real.sqrt (M y)
      rw [div_eq_mul_inv, mul_comm]
    · change (Real.sqrt (M y))⁻¹ * (w y).2 = (w y).2 / Real.sqrt (M y)
      rw [div_eq_mul_inv, mul_comm]
  rw [eq]
  exact (hw.fst.fun_div hs hn).prodMk (hw.snd.fun_div hs hn)

#print axioms cf31GraftPath_contDiffOnOrder31
#print axioms cf31ARRTWOriginalRetainedShape_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
