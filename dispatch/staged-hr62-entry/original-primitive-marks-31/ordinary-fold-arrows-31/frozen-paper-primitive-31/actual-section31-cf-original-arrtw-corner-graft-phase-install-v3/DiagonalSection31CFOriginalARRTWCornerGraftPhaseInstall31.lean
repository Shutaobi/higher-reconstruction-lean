import HigherReconstruction.DiagonalSection31CFOriginalARRTWGraftClosurePacket31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseLocal31

/-! The same original chart installer, applied only after normalization
and closure membership have been proved by separate typed modules.
It keeps the original strict reinsertions and supplies the same
harmonic angular functions at degree C¹ for the A.8 consumer. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
variable {b n : ℕ}

theorem cf31ARRTW_originalCornerGraftPhaseInstall31
    (C : Finset (Slot b n)) (N : Set (Chart ℝ b n)) (hN : IsOpen N)
    (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (Z : CF31ARRTWRetainedSubset31 b n →
      CFDoubleLabels31 b n → List (CF31ARRTWGraftCoordinate31 b n))
    (hZ : ∀ S, cf31ARRTWRetainedGraftLocal31 S (Z S) N y₀)
    (U : {y : (N ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) //
      y.val ∈ cf31A8CornerStrict C} → CFConfPlus31 ℝ b n)
    (common : CF31ARRTWRetainedSubset31 b n → Chart ℝ b n → List CF31MagnifyingStep)
    (hp : ∀ (y : (N ∩ cf31A8CornerSector C : Set (Chart ℝ b n)))
      (_ : y.val ∈ cf31A8CornerStrict C) (S : CF31ARRTWRetainedSubset31 b n),
      ∀ a ∈ common S y.val, 0 < a.2)
    (hread : ∀ (y : (N ∩ cf31A8CornerSector C : Set (Chart ℝ b n)))
      (hy : y.val ∈ cf31A8CornerStrict C) (S : CF31ARRTWRetainedSubset31 b n)
      (i : CFDoubleLabels31 b n) (_ : i ∈ S.val),
      cf31DoubleOpenPoint (U ⟨y,hy⟩) i =
        cf31GraftPath (common S y.val ++ (Z S i).map (fun a => (a.1 y.val,a.2 y.val))) 0)
    (G : Graph b n) :
    ∃ (O : Set (Chart ℝ b n)) (hON : O ⊆ N)
      (κ : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) → cf31ARRTWOpenEllipsoidClosure31 b n)
      (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ),
      IsOpen O ∧ y₀ ∈ O ∧ Continuous κ ∧
      (∀ (y : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)))
        (hy : y.val ∈ cf31A8CornerStrict C), (κ y).val =
        cf31ARRTWOpenEllipsoid31 (U ⟨⟨y.val,hON y.property.1,y.property.2⟩,hy⟩)) ∧
      ∀ e, ContDiffOn ℝ 1 (Θ e) O ∧
        ∀ y : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)),
          Θ e y.val = cf31ARRTWEdgePhase31 G e (κ y).val := by
  obtain ⟨F⟩ := cf31ARRTWOriginalShapeNeighborhood_exists31 1 N hN y₀ hy₀ Z hZ
  let I : CF31ARRTWOriginalGraftIngress31 C N Z :=
    ⟨U,common,fun y S => hp y.val y.property S,
      fun y S i => hread y.val y.property S i.val i.property⟩
  obtain ⟨L⟩ := cf31ARRTWOriginalGraftClosure_exists31 F I
  let O := F.O
  let E := CF31ARRTWOriginalRelative31 C O
  let A (q : CFDoubleOpenPair31 b n) (r : Bool) : Chart ℝ b n → ℝ × ℝ :=
    if r then cf31ARRTWOriginalTailShape31 Z (cf31ARRTWPairSubset31 q) (cf31ARRTWPairSecond31 q)
    else cf31ARRTWOriginalTailShape31 Z (cf31ARRTWPairSubset31 q) (cf31ARRTWPairFirst31 q)
  have hA (q : CFDoubleOpenPair31 b n) (r : Bool) : ContDiffOn ℝ 1 (A q r) O := by
    cases r
    · exact F.shape_smooth (cf31ARRTWPairSubset31 q) (cf31ARRTWPairFirst31 q)
    · exact F.shape_smooth (cf31ARRTWPairSubset31 q) (cf31ARRTWPairSecond31 q)
  have hRead (q : CFDoubleOpenPair31 b n) (r : Bool) (y : E) :
      A q r y.val = cf31ARRTWA8PairFactor31 q r (L.κ y).val := by
    cases r
    · exact (L.shape_read y (cf31ARRTWPairSubset31 q) (cf31ARRTWPairFirst31 q)).symm
    · exact (L.shape_read y (cf31ARRTWPairSubset31 q) (cf31ARRTWPairSecond31 q)).symm
  let Θ (e : Slot b n) (y : Chart ℝ b n) : ℝ × ℝ :=
    cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 (A (cf31DoublePhaseDirectPair G e)) y)
      (bar (cf31ARRTWA8PairAmbientDirection31 (A (cf31DoublePhaseReflectedPair G e)) y))
  refine ⟨O,F.subset_N,L.κ,Θ,F.isOpen_O,F.center_mem,L.continuous_κ,?_,?_⟩
  · intro y hy
    exact L.open_read ⟨y,hy⟩
  · intro e
    let d := cf31DoublePhaseDirectPair G e
    let r := cf31DoublePhaseReflectedPair G e
    refine ⟨(cf31ARRTWEdgePhaseLocal_read31 G e O (A d) (A r) (hA d) (hA r)).1,?_⟩
    intro y
    change cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 (A d) y.val)
      (bar (cf31ARRTWA8PairAmbientDirection31 (A r) y.val)) = _
    rw [cf31ARRTWA8PairAmbientDirection_openRead31 d (A d) y.val (L.κ y).val (fun t => hRead d t y),
      cf31ARRTWA8PairAmbientDirection_openRead31 r (A r) y.val (L.κ y).val (fun t => hRead r t y)]
    rfl

#print axioms cf31ARRTW_originalCornerGraftPhaseInstall31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
