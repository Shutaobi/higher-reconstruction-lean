import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedGraftFactorGerm31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCornerClosureAssembly31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseLocal31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhase31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseContinuous31
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Constructions

/-! Installation in a given published ordered chart. Its data are the
actual finite affine paths from the chart, the actual strictly inward
representatives, and two separating leaves for each subset (from its
least nested ancestor). The common domain is cut out by a finite
intersection over the same retained subsets. The all-subset product,
range closure, and original harmonic phases are the verified ones. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open Filter Topology
open scoped BigOperators
variable {b n : ℕ}

abbrev CF31ARRTWGraftCoordinate31 (b n : ℕ) :=
  (Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ)

def cf31ARRTWGraftTailValue31
    (L : List (CF31ARRTWGraftCoordinate31 b n)) (y : Chart ℝ b n) : ℝ × ℝ :=
  cf31GraftPath (L.map (fun a => (a.1 y,a.2 y))) 0

def cf31ARRTWRetainedGraftLocal31
    (B : CF31ARRTWRetainedSubset31 b n)
    (L : CFDoubleLabels31 b n → List (CF31ARRTWGraftCoordinate31 b n))
    (N : Set (Chart ℝ b n)) (y : Chart ℝ b n) : Prop :=
  let p (z : Chart ℝ b n) (i : CFDoubleLabels31 b n) := cf31ARRTWGraftTailValue31 (L i) z
  (∃ i j : ↥B.val, p y i.val ≠ p y j.val) ∧
    (∀ i ∈ B.val, ∀ a ∈ L i, ContDiffOn ℝ 1 a.1 N ∧ ContDiffOn ℝ 1 a.2 N)

private theorem cf31ARRTWOriginalFactor_graftNeighborhood31
    (B : CF31ARRTWRetainedSubset31 b n)
    (L : CFDoubleLabels31 b n → List (CF31ARRTWGraftCoordinate31 b n))
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y : Chart ℝ b n) (hy : y ∈ N)
    (hL : cf31ARRTWRetainedGraftLocal31 B L N y) :
    ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y ∈ O ∧ O ⊆ N ∧
      (∀ z ∈ O, 0 < cf31ARRTWClusterRadius31 B.val
        (fun i => cf31ARRTWGraftTailValue31 (L i) z)) ∧
      (∀ i : ↥B.val, ContDiffOn ℝ 1
        (fun z => cf31ARRTWClusterShape31 B.val
          (fun j => cf31ARRTWGraftTailValue31 (L j) z) i.val) O) := by
  obtain ⟨⟨i,j,e⟩,hs⟩ := hL
  let t : Chart ℝ b n → ℝ × ℝ := fun z =>
    cf31ARRTWGraftTailValue31 (L i.val) z - cf31ARRTWGraftTailValue31 (L j.val) z
  have hi : ContDiffOn ℝ 1 (fun z => cf31ARRTWGraftTailValue31 (L i.val) z) N :=
    cf31GraftPath_contDiffOn31 (L i.val) (hs i.val i.property)
  have hj : ContDiffOn ℝ 1 (fun z => cf31ARRTWGraftTailValue31 (L j.val) z) N :=
    cf31GraftPath_contDiffOn31 (L j.val) (hs j.val j.property)
  have ht : ContinuousOn t N := (hi.sub hj).continuousOn
  let E : Set (Chart ℝ b n) := N ∩ t ⁻¹' ({0} : Set (ℝ × ℝ))ᶜ
  have hE : IsOpen E := ht.isOpen_inter_preimage hN isClosed_singleton.isOpen_compl
  have hyE : y ∈ E := ⟨hy,sub_ne_zero.mpr e⟩
  obtain ⟨O,hO,hyO,hON,hf,_⟩ := cf31ARRTWRetainedGraftFactor_germ31
    B N hN y hy L hs i j e
  refine ⟨O ∩ E,hO.inter hE,⟨hyO,hyE⟩,fun _ hz => hON hz.1,?_,?_⟩
  · intro z hz
    have he : t z ≠ 0 := hz.2.2
    exact cf31ARRTWLeafClusterRadius_pos31 B
      (fun i => cf31ARRTWGraftTailValue31 (L i) z) i j (sub_ne_zero.mp he)
  · intro i
    exact (hf i).mono Set.inter_subset_left

/-- Assemble local actual factors on one ambient open at the original
center, then obtain the continuous same-label closure map and the
ambient C¹ extension for each frozen edge on the same coordinates. -/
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
  classical
  have hLoc (S : CF31ARRTWRetainedSubset31 b n) :=
    cf31ARRTWOriginalFactor_graftNeighborhood31 S (Z S) N hN y₀ hy₀ (hZ S)
  let P (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose (hLoc S)
  have hP (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose_spec (hLoc S)
  let O : Set (Chart ℝ b n) := N ∩ ⋂ S, P S
  have hO : IsOpen O := hN.inter (isOpen_iInter_of_finite (fun S => (hP S).1))
  have hyO : y₀ ∈ O := ⟨hy₀,Set.mem_iInter.2 (fun S => (hP S).2.1)⟩
  have hON : O ⊆ N := Set.inter_subset_left
  have hOP (S : CF31ARRTWRetainedSubset31 b n) : O ⊆ P S :=
    fun _ hz => Set.mem_iInter.1 hz.2 S
  let E := O ∩ cf31A8CornerSector C
  let p (S : CF31ARRTWRetainedSubset31 b n) (y : Chart ℝ b n)
      (i : CFDoubleLabels31 b n) := cf31ARRTWGraftTailValue31 (Z S i) y
  let a (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) (y : Chart ℝ b n) :=
    cf31ARRTWClusterShape31 S.val (p S y) i.val
  have hs (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
      ContDiffOn ℝ 1 (a S i) O := ((hP S).2.2.2.2 i).mono (hOP S)
  let F (y : E) (S : CF31ARRTWRetainedSubset31 b n) : CF31ARRTWEllipsoid (↥S.val) := by
    have hB : S.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
    have hr : 0 < cf31ARRTWClusterRadius31 S.val (p S y.val) :=
      (hP S).2.2.2.1 y.val (hOP S y.property.1)
    have hm := cf31ARRTWClusterShape_moments31 S.val hB (p S y.val) hr
    let v (i : CFDoubleLabels31 b n) := cf31ARRTWClusterShape31 S.val (p S y.val) i
    refine ⟨fun i => a S i y.val, ?_, ?_, ?_⟩
    · change (∑ i ∈ S.val.attach, (v i.val).1) = 0
      exact (Finset.sum_attach S.val (fun i => (v i).1)).trans hm.1
    · change (∑ i ∈ S.val.attach, (v i.val).2) = 0
      exact (Finset.sum_attach S.val (fun i => (v i).2)).trans hm.2.1
    · change (∑ i ∈ S.val.attach, ((v i.val).1^2+(v i.val).2^2)) = 1
      exact (Finset.sum_attach S.val (fun i => (v i).1^2+(v i).2^2)).trans hm.2.2
  let incl (y : E) : (N ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) :=
    ⟨y.val,hON y.property.1,y.property.2⟩
  let U' (y : {y : E // y.val ∈ cf31A8CornerStrict C}) : CFConfPlus31 ℝ b n :=
    U ⟨incl y.val,y.property⟩
  have hEq (y : E) (hy : y.val ∈ cf31A8CornerStrict C)
      (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
      (F y S).val i = (cf31ARRTWOpenEllipsoid31 (U' ⟨y,hy⟩) S).val i :=
    (cf31ARRTWOpenEllipsoid_ofGraftPrefix31 (U' ⟨y,hy⟩) S (common S y.val)
      (hp (incl y) hy S) (fun i => (Z S i).map (fun a => (a.1 y.val,a.2 y.val)))
      (hread (incl y) hy S) i).symm
  have hF (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
      Continuous (fun y : E => (F y S).val i) := by
    change Continuous (fun y : E => a S i y.val)
    exact ((hs S i).continuousOn.mono Set.inter_subset_left).continuous_restrict
  obtain ⟨κ,hκ,hκF⟩ := cf31ARRTW_originalCornerClosure31 C O hO F hF U' hEq
  let A (q : CFDoubleOpenPair31 b n) (r : Bool) (y : Chart ℝ b n) : ℝ × ℝ :=
    if r then a (cf31ARRTWPairSubset31 q) (cf31ARRTWPairSecond31 q) y
    else a (cf31ARRTWPairSubset31 q) (cf31ARRTWPairFirst31 q) y
  have hA (q : CFDoubleOpenPair31 b n) (r : Bool) : ContDiffOn ℝ 1 (A q r) O := by
    cases r
    · exact hs (cf31ARRTWPairSubset31 q) (cf31ARRTWPairFirst31 q)
    · exact hs (cf31ARRTWPairSubset31 q) (cf31ARRTWPairSecond31 q)
  have hRead (q : CFDoubleOpenPair31 b n) (r : Bool) (y : E) :
      A q r y.val = cf31ARRTWA8PairFactor31 q r (κ y).val := by
    rw [hκF y]
    rfl
  let Θ (e : Slot b n) (y : Chart ℝ b n) : ℝ × ℝ :=
    cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 (A (cf31DoublePhaseDirectPair G e)) y)
      (bar (cf31ARRTWA8PairAmbientDirection31 (A (cf31DoublePhaseReflectedPair G e)) y))
  refine ⟨O,hON,κ,Θ,hO,hyO,hκ,?_,?_⟩
  · intro y hy
    rw [hκF y]
    funext S
    apply Subtype.ext
    funext i
    exact hEq y hy S i
  · intro e
    let d := cf31DoublePhaseDirectPair G e
    let r := cf31DoublePhaseReflectedPair G e
    refine ⟨(cf31ARRTWEdgePhaseLocal_read31 G e O (A d) (A r) (hA d) (hA r)).1,?_⟩
    intro y
    change cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 (A d) y.val)
      (bar (cf31ARRTWA8PairAmbientDirection31 (A r) y.val)) = _
    rw [cf31ARRTWA8PairAmbientDirection_openRead31 d (A d) y.val (κ y).val (fun t => hRead d t y),
      cf31ARRTWA8PairAmbientDirection_openRead31 r (A r) y.val (κ y).val (fun t => hRead r t y)]
    rfl

#print axioms cf31ARRTW_originalCornerGraftPhaseInstall31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
