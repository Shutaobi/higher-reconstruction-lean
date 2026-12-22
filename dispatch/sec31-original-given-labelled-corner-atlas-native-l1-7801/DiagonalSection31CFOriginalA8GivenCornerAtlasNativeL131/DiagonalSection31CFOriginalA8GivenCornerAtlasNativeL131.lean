import HigherReconstruction.DiagonalSection31CFOriginalA8FiniteCornerLabelCover31
import HigherReconstruction.DiagonalSection31CFOriginalA8CompactCoefficientContinuous31
import HigherReconstruction.DiagonalSection31CFOriginalA8PrecompactChartPieces31
import HigherReconstruction.DiagonalSection31CFOriginalA8ChartPieceAbsoluteL131

/-! Absolute convergence on the literal first-aerial A.8 chamber.
The inputs are the given compact corner atlas, its labelled harmonic
phase restrictions and ordinary smooth chart data. The neighborhoods,
finite precompact cover, disjoint pieces and their L¹ bounds are
constructed below, never assumed among the atlas data. No determinant
sign, signed compact integral, or codimension-one Stokes is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

variable {b n : ℕ}

theorem cf31OriginalA8_nativeL1_of_givenLabelledCornerAtlas31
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
    (F : ι → Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (Θ : ι → Slot b n → Chart ℝ b n → ℝ × ℝ)
    (L : ι → Slot b n → Chart ℝ b n → Chart ℝ b n →L[ℝ] ℝ × ℝ)
    (hV : ∀ i, IsOpen (V i)) (hW : ∀ i, IsOpen (W i)) (hc : (⋃ i, V i) = Set.univ)
    (hint : ∀ i (z : V i), (c i z).val.val ∈ cf31A8CornerStrict (C i) ↔
      z.val ∈ Set.range j)
    (hf : ∀ i (q : cf31OriginalOpenOrbit b n) (hq : j q ∈ V i),
      f i (c i ⟨j q, hq⟩).val.val =
        ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) q).val)
    (hrep : ∀ i (z : V i) (e : Slot b n), Θ i e (c i z).val.val = θ e z.val)
    (hd : ∀ i y, y ∈ cf31A8CornerChartRange31 (C i) (W i) →
      y ∈ cf31A8CornerStrict (C i) → HasFDerivAt (f i) (F i y) y)
    (hΘ : ∀ i y, y ∈ cf31A8CornerChartRange31 (C i) (W i) →
      y ∈ cf31A8CornerStrict (C i) → ∀ e, HasFDerivAt (Θ i e) (L i e y) y)
    (hΘc : ∀ i e, ContinuousOn (Θ i e) (cf31A8CornerChartRange31 (C i) (W i)))
    (hLc : ∀ i e q, ContinuousOn (fun y => L i e y (Pi.single q 1))
      (cf31A8CornerChartRange31 (C i) (W i))) :
    Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) (actualRealChartVolume31 b n) ∧
      cf31ActualOpenA8AbsoluteMeasure G Set.univ < ⊤ := by
  obtain ⟨m, k, p, hcover⟩ :=
    cf31OriginalA8_finiteCornerLabelCover31 j V C W c f hV hW hc hint hf
  let U (i : Fin m) := (p i).domain
  let K (i : Fin m) := (p i).closurePatch
  let a (i : Fin m) := cf31OriginalA8CompactPhaseCoefficient31 (Θ (k i)) (L (k i))
  have hdom (i : Fin m) {y : Chart ℝ b n} (hy : y ∈ U i) :
      y ∈ cf31A8CornerChartRange31 (C (k i)) (W (k i)) :=
    (p i).closure_subset ((p i).domain_subset hy)
  have hfd (i : Fin m) (y : Chart ℝ b n) (hy : y ∈ U i) :
      HasFDerivAt (f (k i)) (F (k i) y) y :=
    hd (k i) y (hdom i hy) ((p i).domain_strict hy)
  have hac (i : Fin m) : ContinuousOn (a i) (K i) :=
    cf31OriginalA8CompactPhaseCoefficient_continuousOn31 (Θ (k i)) (L (k i)) (K i)
      (fun e => (hΘc (k i) e).mono (p i).closure_subset)
      (fun e q => (hLc (k i) e q).mono (p i).closure_subset)
  obtain ⟨s, hsub, hs, hL, hUcover, _⟩ := cf31OriginalA8_disjointPrecompactChartPieces31
    U K (fun i => f (k i)) (fun i => F (k i)) a
    (fun i => (p i).domain_open) (fun i => (p i).closure_compact)
    (fun i => (p i).domain_subset) hac (fun i => (p i).injOn) hfd hcover
  have hread (i : Fin m) (y : Chart ℝ b n) (hy : y ∈ s i) :
      a i y = cf31NormalizedA8WedgeEval G (f (k i) y) (fun q => F (k i) y (Pi.single q 1)) := by
    have h : y ∈ U i := hsub i hy
    have hr (z : U i) (e : Slot b n) : Θ (k i) e z.val = θ e (j ((p i).orbit z)) := by
      let z' : V (k i) := ⟨j ((p i).orbit z), (p i).neighborhood_subset ((p i).orbit_mem z)⟩
      exact (congrArg (Θ (k i) e) ((p i).chart z)).symm.trans (hrep (k i) z' e)
    exact cf31OriginalA8CompactPhaseCoefficient_labelledRead31 G j θ hAA hAG
      (U i) (f (k i)) (F (k i)) ((p i).orbit) ((p i).coord)
      (Θ (k i)) (L (k i)) hr (p i).domain_open h (hfd i y h)
      (hΘ (k i) y (hdom i h) ((p i).domain_strict h))
  have hp (i : Fin m) : IntegrableOn (cf31AmbientNormalizedA8 G) (f (k i) '' s i)
      (actualRealSlotVolume31 b n) :=
    cf31ActualA8_chartPieceIntegrableOfDerivativeFrame31 G (s i) (f (k i)) (F (k i)) (a i)
      (hs i) ((p i).injOn.mono (hsub i))
      (fun y hy => (hfd i y (hsub i hy)).hasFDerivWithinAt) (hread i) (hL i)
  have hi : IntegrableOn (cf31AmbientNormalizedA8 G) (actualRealChartDomain31 b n)
      (actualRealSlotVolume31 b n) := by
    rw [← hUcover]
    exact integrableOn_finite_iUnion.2 hp
  have hnative := (cf31AmbientNormalizedA8_integrable_iff G).1 hi
  exact ⟨hnative, (cf31ActualOpenA8_integrable_iff_finiteAbsoluteMass G hnative.1).1 hnative⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_nativeL1_of_givenLabelledCornerAtlas31
