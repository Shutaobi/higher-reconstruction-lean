import HigherReconstruction.DiagonalSection31CFOriginalA8GivenC1CornerAtlasL131
import HigherReconstruction.DiagonalSection31CFOriginalA8RestrictChartToEdgeGerms31

/-! The published smooth phase maps need only pointwise ambient C¹
extensions in the given corner atlas. At every original chart center
restrict that same chart to the common domain of its finitely many
labelled local extensions. The compact selection takes place after
that restriction. No chart-wide extension, change of orientation,
or signed integral is supplied as an input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

variable {b n : ℕ}

theorem cf31OriginalA8_nativeL1_of_pointwiseC1CornerAtlas31
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] (G : Graph b n)
    (j : cf31OriginalOpenOrbit b n → X) (θ : Slot b n → X → ℝ × ℝ)
    (hAA : ∀ (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31AerialPairPhase (cf31ForgetAerialOrbit G e i h q))
    (hAG : ∀ (e : Slot b n) (i : Fin n) (_h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31GroundPairPhase (cf31ForgetGroundOrbit G e i q))
    (V : ι → Set X) (C : ι → Finset (Slot b n))
    (W : (i : ι) → Set (cf31A8CornerSector (C i))) (c : (i : ι) → V i ≃ₜ W i)
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (hV : ∀ i, IsOpen (V i)) (hW : ∀ i, IsOpen (W i)) (hc : (⋃ i, V i) = Set.univ)
    (hint : ∀ i (z : V i), (c i z).val.val ∈ cf31A8CornerStrict (C i) ↔
      z.val ∈ Set.range j)
    (hf : ∀ i (q : cf31OriginalOpenOrbit b n) (hq : j q ∈ V i),
      f i (c i ⟨j q, hq⟩).val.val =
        ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) q).val)
    (htrans : ∀ i y, y ∈ cf31A8CornerChartRange31 (C i) (W i) →
      y ∈ cf31A8CornerStrict (C i) → DifferentiableAt ℝ (f i) y)
    (hgerm : ∀ i (x : V i) (e : Slot b n),
      ∃ (N : Set (Chart ℝ b n)) (Θ : Chart ℝ b n → ℝ × ℝ),
        IsOpen N ∧ (c i x).val.val ∈ N ∧ ContDiffOn ℝ 1 Θ N ∧
        (∀ z : V i, (c i z).val.val ∈ N → Θ (c i z).val.val = θ e z.val)) :
    Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) (actualRealChartVolume31 b n) ∧
      cf31ActualOpenA8AbsoluteMeasure G Set.univ < ⊤ := by
  let A := Σ i : ι, V i
  let N (a : A) (e : Slot b n) := Classical.choose (hgerm a.1 a.2 e)
  let Θ (a : A) (e : Slot b n) := Classical.choose (Classical.choose_spec (hgerm a.1 a.2 e))
  have hlocal (a : A) (e : Slot b n) :
      IsOpen (N a e) ∧ (c a.1 a.2).val.val ∈ N a e ∧ ContDiffOn ℝ 1 (Θ a e) (N a e) ∧
      (∀ z : V a.1, (c a.1 z).val.val ∈ N a e → Θ a e (c a.1 z).val.val = θ e z.val) :=
    Classical.choose_spec (Classical.choose_spec (hgerm a.1 a.2 e))
  let hcut (a : A) := cf31OriginalA8_restrictGivenChartToEdgeGerms31
    (V a.1) (C a.1) (W a.1) (c a.1) a.2 (hV a.1) (hW a.1) (N a)
    (fun e => (hlocal a e).1) (fun e => (hlocal a e).2.1)
  let V' (a : A) := Classical.choose (hcut a)
  let W' (a : A) := Classical.choose (Classical.choose_spec (hcut a))
  let c' (a : A) := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcut a)))
  have hch (a : A) :
      IsOpen (V' a) ∧ IsOpen (W' a) ∧ a.2.val ∈ V' a ∧
      (∃ hVV : V' a ⊆ V a.1,
        ∀ z : V' a, (c' a z).val = (c a.1 ⟨z.val, hVV z.property⟩).val) ∧
      W' a = W a.1 ∩ ((Subtype.val : cf31A8CornerSector (C a.1) → Chart ℝ b n) ⁻¹' ⋂ e, N a e) ∧
      (∀ e, cf31A8CornerChartRange31 (C a.1) (W' a) ⊆ N a e) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcut a)))
  let old (a : A) (z : V' a) : V a.1 :=
    ⟨z.val, (Classical.choose ((hch a).2.2.2.1)) z.property⟩
  have hsame (a : A) (z : V' a) : (c' a z).val.val = (c a.1 (old a z)).val.val :=
    congrArg Subtype.val ((Classical.choose_spec ((hch a).2.2.2.1)) z)
  have hc' : (⋃ a : A, V' a) = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    intro x _
    have hx : x ∈ ⋃ i, V i := by
      rw [hc]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    let a : A := ⟨i, ⟨x, hi⟩⟩
    exact Set.mem_iUnion.2 ⟨a, (hch a).2.2.1⟩
  have hsub (a : A) :
      cf31A8CornerChartRange31 (C a.1) (W' a) ⊆ cf31A8CornerChartRange31 (C a.1) (W a.1) := by
    rintro y ⟨w, hw, eq⟩
    have hw' : w ∈ W a.1 := by
      rw [(hch a).2.2.2.2.1] at hw
      exact hw.1
    exact ⟨w, hw', eq⟩
  refine cf31OriginalA8_nativeL1_of_givenC1CornerAtlas31 G j θ hAA hAG
    V' (fun a => C a.1) W' c' (fun a => f a.1) Θ N
    (fun a => (hch a).1) (fun a => (hch a).2.1) hc' ?_ ?_ ?_
    (fun a y hy hs => htrans a.1 y (hsub a hy) hs)
    (fun a e => (hlocal a e).1) (fun a e => (hch a).2.2.2.2.2 e)
    (fun a e => (hlocal a e).2.2.1)
  · intro a z
    rw [hsame a z]
    exact hint a.1 (old a z)
  · intro a q hq
    let z : V' a := ⟨j q, hq⟩
    change f a.1 (c' a z).val.val = _
    rw [hsame a z]
    exact hf a.1 q (old a z).property
  · intro a z e
    have hmem : (c' a z).val.val ∈ N a e :=
      (hch a).2.2.2.2.2 e ⟨(c' a z).val, (c' a z).property, rfl⟩
    have he := hsame a z
    have hmem' : (c a.1 (old a z)).val.val ∈ N a e := by
      rw [← he]
      exact hmem
    exact (congrArg (Θ a e) he).trans ((hlocal a e).2.2.2 (old a z) hmem')

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_nativeL1_of_pointwiseC1CornerAtlas31
