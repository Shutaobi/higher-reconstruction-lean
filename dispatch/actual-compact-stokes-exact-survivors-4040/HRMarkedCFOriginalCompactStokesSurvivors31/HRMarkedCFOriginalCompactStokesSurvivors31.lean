import HigherReconstruction.HRMarkedCFOriginalS1SameFaceMeasure31
import HigherReconstruction.HRMarkedCFOriginalS1OutsideArcCensus31
import HigherReconstruction.HRMarkedCFOriginalCompactStokesArithmetic31

/-! Exact finite all-S1 census on the same real graph boundaries.
Wrong planar degrees and duplicated contracted edges are discarded
algebraically; the genuine remaining face coordinates use the same
measured product chart and the named higher planar/circle inputs.
Then the only surviving S1 summands are the actual two-point ones. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration InteriorFace RealFace
open scoped Classical BigOperators
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
  {b m : ℕ} {G : Codim b m} (A : Analytic K k)
  (D₁ : ∀ p : CFOriginalOrderedS1Label31 b, CFOriginalS1FaceInputs31 K p.val G)
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 175000

def cfOriginalS1Good31 (G : Codim b m) (p : CFOriginalOrderedS1Label31 b) : Prop :=
  (internal G p.val ∅).card = 2*p.val.card-3 ∧
    Function.Injective (cfOriginalS1ContractedEndpoints31 p.val G)

variable (geometric : ∀ p, cfOriginalS1Good31 G p → Nonempty (CFOriginalS1SameFaceMeasure31 (D₁ p) A))

def cfOriginalS1ActualPairValue31 (p : CFOriginalOrderedS1Label31 b) : k :=
  if h : p.val.card=2 ∧ cfOriginalS1Good31 G p then
    let H := Classical.choice (geometric p h.2)
    A.scalar ((-1:K) * H.frame.rowSign) * (A.volumes (b+1-p.val.card) m).weight H.frame.outerGraph
  else 0

theorem cfOriginalS1ActualPairValue_eq31 (p : CFOriginalOrderedS1Label31 b) :
    (D₁ p).originalValue A = cfOriginalS1ActualPairValue31 A D₁ geometric p := by
  by_cases hc : (internal G p.val ∅).card = 2*p.val.card-3
  · by_cases hs : Function.Injective (cfOriginalS1ContractedEndpoints31 p.val G)
    · have hgood : cfOriginalS1Good31 G p := ⟨hc,hs⟩
      have hh := (Classical.choice (geometric p hgood)).originalValue_pullOnlyPair31 p.property
      by_cases h : p.val.card=2
      · rw [if_pos h] at hh
        simpa only [cfOriginalS1ActualPairValue31,dif_pos (show p.val.card=2 ∧ cfOriginalS1Good31 G p from
          ⟨h,hgood⟩)] using hh
      · rw [if_neg h] at hh
        simpa only [cfOriginalS1ActualPairValue31,dif_neg (show ¬(p.val.card=2 ∧ cfOriginalS1Good31 G p) from
          fun z => h z.1)] using hh
    · obtain ⟨i⟩ := cfOriginalS1ActualInsideEnumerate31 p.val G hc
      let j := cfOriginalS1OutsideArcs_index31 p.val G p.property hc
      have hh := (D₁ p).originalValue_duplicateOuter31 A i j hs
      simpa only [cfOriginalS1ActualPairValue31,dif_neg (show ¬(p.val.card=2 ∧ cfOriginalS1Good31 G p) from
        fun z => hs z.2.2)] using hh
  · have hh := (D₁ p).originalValue_wrongDegree31 A hc
    simpa only [cfOriginalS1ActualPairValue31,dif_neg (show ¬(p.val.card=2 ∧ cfOriginalS1Good31 G p) from
      fun z => hc z.2.1)] using hh

theorem cfOriginalS1Sum_onlyActualPairs31 :
    (∑ p : CFOriginalOrderedS1Label31 b, (D₁ p).originalValue A) =
      ∑ p ∈ (Finset.univ.filter fun p : CFOriginalOrderedS1Label31 b => p.val.card=2 ∧ cfOriginalS1Good31 G p),
        cfOriginalS1ActualPairValue31 A D₁ geometric p := by
  calc
    (∑ p : CFOriginalOrderedS1Label31 b, (D₁ p).originalValue A) =
        ∑ p : CFOriginalOrderedS1Label31 b, cfOriginalS1ActualPairValue31 A D₁ geometric p :=
      Finset.sum_congr rfl fun p _ => cfOriginalS1ActualPairValue_eq31 A D₁ geometric p
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp h
      have h' : ¬(p.val.card=2 ∧ cfOriginalS1Good31 G p) := fun x => h (Finset.mem_filter.mpr ⟨hp,x⟩)
      simp only [cfOriginalS1ActualPairValue31,dif_neg h']

theorem cfOriginalCompactStokes_onlyActualSurvivors31
    (D₂ : ∀ p : CFKontsevichOrderedS2Label31 b m, CFOriginalS2FaceInputs31 K (cfKontsevichOrderedS2ToRealFace31 G p))
    (H : CFOriginalCompactIntegralRead31 D₂ D₁) :
    letI := cfOriginalOrderedS2Fintype31 b m
    (∑ p ∈ (Finset.univ.filter fun p => (cfKontsevichOrderedS2ToRealFace31 G p).Clean),
        (D₂ p).originalValue A) +
      (∑ q ∈ (Finset.univ.filter fun q : CFOriginalOrderedS1Label31 b => q.val.card=2 ∧ cfOriginalS1Good31 G q),
        cfOriginalS1ActualPairValue31 A D₁ geometric q) = 0 := by
  letI := cfOriginalOrderedS2Fintype31 b m
  have h := cfOriginalCompactStokes_onlyCleanS231 D₂ D₁ A H
  rw [cfOriginalS1Sum_onlyActualPairs31 A D₁ geometric] at h
  exact h

#print axioms cfOriginalS1ActualPairValue_eq31
#print axioms cfOriginalS1Sum_onlyActualPairs31
#print axioms cfOriginalCompactStokes_onlyActualSurvivors31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
