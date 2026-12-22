import HigherReconstruction.DiagonalSection31CFOriginalA8CompactCoefficientRead31
import HigherReconstruction.DiagonalSection31CFOriginalA8CompactInteriorFiniteCover31
import HigherReconstruction.DiagonalSection31CFOriginalA8PrecompactChartPieces31

/-! A finite assembly on the same published labelled compact atlas:
select charts on the compact carrier, disjointify the original open
images, and use the true harmonic phase germs of both target types.
No asserted compact signed integral or Stokes equation is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped BigOperators Classical

variable {b n : ℕ}

theorem cf31OriginalA8_nativeL1_of_labelledPrecompactAtlas31
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (G : Graph b n)
    (j : cf31OriginalOpenOrbit b n → X)
    (θ : Slot b n → X → ℝ × ℝ)
    (hAA : ∀ (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31AerialPairPhase (cf31ForgetAerialOrbit G e i h q))
    (hAG : ∀ (e : Slot b n) (i : Fin n) (_h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31GroundPairPhase (cf31ForgetGroundOrbit G e i q))
    (V : ι → Set X) (U K : ι → Set (Chart ℝ b n))
    (f : ι → Chart ℝ b n → Chart ℝ b n)
    (F : ι → Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (o : (i : ι) → U i → cf31OriginalOpenOrbit b n)
    (Θ : ι → Slot b n → Chart ℝ b n → ℝ × ℝ)
    (L : ι → Slot b n → Chart ℝ b n → Chart ℝ b n →L[ℝ] ℝ × ℝ)
    (hV : ∀ i, IsOpen (V i)) (hcover : (⋃ i, V i) = Set.univ)
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsCompact (K i)) (hUK : ∀ i, U i ⊆ K i)
    (hinc : ∀ i (x : OpenChart ℝ b n),
      j ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)).symm x) ∈ V i ↔
        x.val ∈ f i '' U i)
    (hcoord : ∀ i (y : U i),
      ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) (o i y)).val = f i y.val)
    (hrep : ∀ i (y : U i) (e : Slot b n), Θ i e y.val = θ e (j (o i y)))
    (hf : ∀ i, Set.InjOn (f i) (U i))
    (hd : ∀ i y, y ∈ U i → HasFDerivAt (f i) (F i y) y)
    (hpos : ∀ i y, y ∈ U i → 0 < (F i y).det)
    (hΘ : ∀ i y, y ∈ U i → ∀ e, HasFDerivAt (Θ i e) (L i e y) y)
    (hcoef : ∀ i, ContinuousOn (cf31OriginalA8CompactPhaseCoefficient31 (Θ i) (L i)) (K i)) :
    Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) (actualRealChartVolume31 b n) ∧
      cf31ActualOpenA8AbsoluteMeasure G Set.univ < ⊤ := by
  let χ := cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)
  let a (i : ι) := cf31OriginalA8CompactPhaseCoefficient31 (Θ i) (L i)
  have htarget (i : ι) : f i '' U i ⊆ actualRealChartDomain31 b n := by
    rintro x ⟨y, hy, e⟩
    let z := χ (o i ⟨y, hy⟩)
    have hz : z.val = f i y := hcoord i ⟨y, hy⟩
    have hzx : z.val = x := hz.trans e
    have hdom : z.val ∈ actualRealChartDomain31 b n :=
      ⟨z.property.1, z.property.2.1, z.property.2.2⟩
    rwa [hzx] at hdom
  obtain ⟨m, k, _, hfin⟩ := cf31OriginalA8_compactInteriorFiniteCover31
    (fun x : OpenChart ℝ b n => j (χ.symm x)) V U f hV hcover hinc htarget
  obtain ⟨s, hsub, hs, hL, hUcover, hdisj⟩ := cf31OriginalA8_disjointPrecompactChartPieces31
    (fun i => U (k i)) (fun i => K (k i))
    (fun i => f (k i)) (fun i => F (k i)) (fun i => a (k i))
    (fun i => hU (k i)) (fun i => hK (k i)) (fun i => hUK (k i)) (fun i => hcoef (k i))
    (fun i => hf (k i)) (fun i => hd (k i)) hfin
  have hread (i : Fin m) (y : Chart ℝ b n) (hy : y ∈ s i) :
      a (k i) y = cf31NormalizedA8WedgeEval G (f (k i) y) (fun q => F (k i) y (Pi.single q 1)) := by
    have h := hsub i hy
    exact cf31OriginalA8CompactPhaseCoefficient_labelledRead31 G j θ hAA hAG
      (U (k i)) (f (k i)) (F (k i)) (o (k i)) (hcoord (k i))
      (Θ (k i)) (L (k i)) (hrep (k i)) (hU (k i)) h (hd (k i) y h) (hΘ (k i) y h)
  let I : ℝ := ∑ i, ∫ y in s i, a (k i) y ∂(actualRealSlotVolume31 b n)
  obtain ⟨hInt, hMass, _⟩ := cf31ActualA8_of_publishedOrientedChartRead31 G
    s (fun i => f (k i)) (fun i => F (k i)) (fun i => a (k i)) I hs
    (fun i => (hf (k i)).mono (hsub i))
    (fun i y hy => (hd (k i) y (hsub i hy)).hasFDerivWithinAt)
    (fun i y hy => hpos (k i) y (hsub i hy)) hread hL hUcover hdisj rfl
  exact ⟨hInt, hMass⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_nativeL1_of_labelledPrecompactAtlas31
