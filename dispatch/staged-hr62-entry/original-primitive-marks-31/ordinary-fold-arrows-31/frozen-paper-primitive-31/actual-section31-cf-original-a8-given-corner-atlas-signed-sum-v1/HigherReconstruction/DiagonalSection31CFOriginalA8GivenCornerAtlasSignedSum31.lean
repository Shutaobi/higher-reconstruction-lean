import HigherReconstruction.DiagonalSection31CFOriginalA8FiniteCornerLabelCover31
import HigherReconstruction.DiagonalSection31CFOriginalA8CompactCoefficientContinuous31
import HigherReconstruction.DiagonalSection31CFOriginalA8PrecompactChartPieces31
import HigherReconstruction.DiagonalSection31CFOriginalA8SignedSumCornerLifts31

/-! From the same given compact corner atlas, construct a finite
first-index measurable partition of the original open A.8 chart. Its
lifted coordinate pieces add only their own top-null corner points.
Record the original printed weight as the finite signed coordinate
sum; this is not an identification of a published global integral. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped BigOperators Classical

variable {b n : ℕ}

theorem cf31OriginalA8_signedSum_of_givenLabelledCornerAtlas31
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
    ∃ (m : ℕ) (k : Fin m → ι)
      (p : (i : Fin m) → CF31OriginalA8CornerLabelPatch j
        (V (k i)) (C (k i)) (W (k i)) (c (k i)) (f (k i)))
      (s : Fin m → Set (Chart ℝ b n)),
      (∀ i, s i ⊆ (p i).domain) ∧
      (∀ i, MeasurableSet (s i)) ∧
      (∀ i, MeasurableSet (cf31A8CornerLiftCell31 (C (k i)) (s i)) ∧
        cf31A8CornerLiftCell31 (C (k i)) (s i) ⊆ (p i).closurePatch ∧
        cf31A8CornerLiftCell31 (C (k i)) (s i) ⊆ cf31A8CornerSector (C (k i)) ∧
        cf31A8CornerLiftCell31 (C (k i)) (s i) ∩ cf31A8CornerStrict (C (k i)) = s i) ∧
      (⋃ i, f (k i) '' s i) = actualRealChartDomain31 b n ∧
      Pairwise (fun i j => Disjoint (f (k i) '' s i) (f (k j) '' s j)) ∧
      (actualRealAnalytic31.volumes b n).weight G =
        ∑ i, ∫ y in cf31A8CornerLiftCell31 (C (k i)) (s i),
          cf31A8OrientedCoefficient (F (k i))
            (cf31OriginalA8CompactPhaseCoefficient31 (Θ (k i)) (L (k i))) y
              ∂(actualRealSlotVolume31 b n) := by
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
  obtain ⟨s, hsub, hs, hL, hUcover, hdisj⟩ := cf31OriginalA8_disjointPrecompactChartPieces31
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
  have hsK (i : Fin m) : s i ⊆ K i := (hsub i).trans (p i).domain_subset
  have hstrict (i : Fin m) : s i ⊆ cf31A8CornerStrict (C (k i)) :=
    (hsub i).trans (p i).domain_strict
  have hclosed (i : Fin m) :=
    cf31A8CornerLiftCell_spec31 (C (k i)) (s i) (K i) (hs i) (hsK i)
      (p i).closure_compact (hstrict i)
  have hweight := cf31ActualA8_signedSumOverCornerLifts31 G (fun i => C (k i)) s K
    (fun i => f (k i)) (fun i => F (k i)) a hs (fun i => (p i).closure_compact)
    hsK hstrict (fun i => (p i).injOn.mono (hsub i))
    (fun i y hy => (hfd i y (hsub i hy)).hasFDerivWithinAt) hread hL hUcover hdisj
  exact ⟨m, k, p, s, hsub, hs, hclosed, hUcover, hdisj, hweight⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_signedSum_of_givenLabelledCornerAtlas31
