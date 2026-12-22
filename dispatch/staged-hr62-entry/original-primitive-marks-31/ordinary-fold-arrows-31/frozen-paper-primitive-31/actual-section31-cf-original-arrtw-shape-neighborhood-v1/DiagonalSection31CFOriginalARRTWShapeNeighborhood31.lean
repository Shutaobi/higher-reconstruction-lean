import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedShapeRegularity31
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Constructions

/-! One finite shrink for the actual common normalized factors,
independent of top forms and the particular chart's original raw
representative. Its indices are all original retained subsets of the
literal doubled label set, not a chosen subset of graph edges. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

abbrev CF31ARRTWGraftCoordinate31 (b n : ℕ) :=
  (Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ)

def cf31ARRTWGraftTailValue31
    (L : List (CF31ARRTWGraftCoordinate31 b n)) (y : Chart ℝ b n) : ℝ × ℝ :=
  cf31GraftPath (L.map (fun a => (a.1 y,a.2 y))) 0

abbrev CF31ARRTWOriginalTails31 (b n : ℕ) :=
  CF31ARRTWRetainedSubset31 b n → CFDoubleLabels31 b n → List (CF31ARRTWGraftCoordinate31 b n)

def cf31ARRTWRetainedGraftLocal_at31 (k : WithTop ℕ∞)
    (B : CF31ARRTWRetainedSubset31 b n)
    (L : CFDoubleLabels31 b n → List (CF31ARRTWGraftCoordinate31 b n))
    (N : Set (Chart ℝ b n)) (y : Chart ℝ b n) : Prop :=
  (∃ i j : ↥B.val, cf31ARRTWGraftTailValue31 (L i.val) y ≠ cf31ARRTWGraftTailValue31 (L j.val) y) ∧
    (∀ i ∈ B.val, ∀ a ∈ L i, ContDiffOn ℝ k a.1 N ∧ ContDiffOn ℝ k a.2 N)

abbrev cf31ARRTWRetainedGraftLocal31
    (B : CF31ARRTWRetainedSubset31 b n)
    (L : CFDoubleLabels31 b n → List (CF31ARRTWGraftCoordinate31 b n))
    (N : Set (Chart ℝ b n)) (y : Chart ℝ b n) : Prop :=
  cf31ARRTWRetainedGraftLocal_at31 1 B L N y

def cf31ARRTWOriginalTailShape31 (Z : CF31ARRTWOriginalTails31 b n)
    (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val)
    (y : Chart ℝ b n) : ℝ × ℝ :=
  cf31ARRTWClusterShape31 S.val (fun j => cf31ARRTWGraftTailValue31 (Z S j) y) i.val

structure CF31ARRTWOriginalShapeNeighborhood31 (k : WithTop ℕ∞)
    (N : Set (Chart ℝ b n)) (y₀ : Chart ℝ b n) (Z : CF31ARRTWOriginalTails31 b n) where
  O : Set (Chart ℝ b n)
  isOpen_O : IsOpen O
  center_mem : y₀ ∈ O
  subset_N : O ⊆ N
  radius_pos : ∀ (S : CF31ARRTWRetainedSubset31 b n) (y : Chart ℝ b n) (_ : y ∈ O),
    0 < cf31ARRTWClusterRadius31 S.val (fun j => cf31ARRTWGraftTailValue31 (Z S j) y)
  shape_smooth : ∀ (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val),
    ContDiffOn ℝ k (cf31ARRTWOriginalTailShape31 Z S i) O

private theorem cf31ARRTWOriginalShapeNeighborhood_at31
    (k : WithTop ℕ∞) (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (Z : CF31ARRTWOriginalTails31 b n) (S : CF31ARRTWRetainedSubset31 b n)
    (hZ : cf31ARRTWRetainedGraftLocal_at31 k S (Z S) N y₀) :
    ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      (∀ y ∈ O,
        0 < cf31ARRTWClusterRadius31 S.val (fun j => cf31ARRTWGraftTailValue31 (Z S j) y)) ∧
      ∀ i : ↥S.val, ContDiffOn ℝ k (cf31ARRTWOriginalTailShape31 Z S i) O := by
  obtain ⟨⟨i,j,e⟩,h⟩ := hZ
  exact cf31ARRTWOriginalRetainedShape_contDiffOn31 S N hN
    (fun j y => cf31ARRTWGraftTailValue31 (Z S j) y)
    (fun t ht => cf31GraftPath_contDiffOnOrder31 (Z S t) (h t ht)) y₀ hy₀ i j e

theorem cf31ARRTWOriginalShapeNeighborhood_exists31
    (k : WithTop ℕ∞) (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (Z : CF31ARRTWOriginalTails31 b n)
    (hZ : ∀ S, cf31ARRTWRetainedGraftLocal_at31 k S (Z S) N y₀) :
    Nonempty (CF31ARRTWOriginalShapeNeighborhood31 k N y₀ Z) := by
  have h (S : CF31ARRTWRetainedSubset31 b n) :=
    cf31ARRTWOriginalShapeNeighborhood_at31 k N hN y₀ hy₀ Z S (hZ S)
  let P (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose (h S)
  have hP (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose_spec (h S)
  let O : Set (Chart ℝ b n) := N ∩ ⋂ S, P S
  have hO : IsOpen O := hN.inter (isOpen_iInter_of_finite (fun S => (hP S).1))
  have hyO : y₀ ∈ O := ⟨hy₀,Set.mem_iInter.mpr (fun S => (hP S).2.1)⟩
  have hOP (S : CF31ARRTWRetainedSubset31 b n) : O ⊆ P S :=
    fun _ hy => Set.mem_iInter.mp hy.2 S
  refine ⟨⟨O,hO,hyO,Set.inter_subset_left,?_,?_⟩⟩
  · intro S y hy
    exact (hP S).2.2.2.1 y (hOP S hy)
  · intro S i
    exact ((hP S).2.2.2.2 i).mono (hOP S)

#print axioms cf31ARRTWOriginalShapeNeighborhood_exists31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
