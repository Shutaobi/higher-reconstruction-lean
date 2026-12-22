import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralRetainedPathOrder31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedShapeRegularity31

/-! On the strict part of the actual labelled graft chart the reconstructed
doubled points are distinct. Separation is proved first after removing the
true common prefix and then survives reinsertion because all active radii
in that prefix are positive. At a boundary center the prefix may vanish,
but the corresponding full original two-label retained factor is still read.
No hypothesis of injectivity of the graft points. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWOriginalGraftedPoints31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (y : Chart ℝ b n) (i : CFDoubleLabels31 b n) : ℝ × ℝ :=
  cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafPath31 F i).map a) y

private theorem cf31ARRTWGraftScale_pos31 (L : List CF31MagnifyingStep)
    (h : ∀ a ∈ L, 0 < a.2) : 0 < cf31GraftScale L := by
  induction L with
  | nil => exact zero_lt_one
  | cons a L ih =>
    exact mul_pos (h a (List.mem_cons_self))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem cf31ARRTWOriginalGrafted_eqPairFactor31
    {k : WithTop ℕ∞} (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (smooth : ∀ B ∈ F, ContDiffOn ℝ k (a B).1 N ∧ ContDiffOn ℝ k (a B).2 N)
    (active : ∀ B ∈ F, 1 < B.card → B ≠ Finset.univ → (a B).2 y₀ = 0)
    (apart : ∀ B ∈ F, ∀ C ∈ cf31ARRTWOriginalChildren31 F B,
      ∀ D ∈ cf31ARRTWOriginalChildren31 F B, C ≠ D → (a C).1 y₀ ≠ (a D).1 y₀)
    (S : CF31ARRTWRetainedSubset31 b n) :
    ∃ V : Set (Chart ℝ b n), IsOpen V ∧ y₀ ∈ V ∧ V ⊆ N ∧
      ∀ y ∈ V, (∀ B ∈ F, 0 < (a B).2 y) →
        ∃ i j : ↥S.val, cf31ARRTWOriginalGraftedPoints31 F a y i.val ≠
          cf31ARRTWOriginalGraftedPoints31 F a y j.val := by
  obtain ⟨c,Z,read,mem,smoothZ,i,j,hij⟩ :=
    cf31ARRTWOriginalRetainedPaths_packetOrder31 F root singletons laminar N y₀ a smooth active apart S
  let z (l : CFDoubleLabels31 b n) (y : Chart ℝ b n) := cf31ARRTWGraftTailValue31 (Z l) y
  let V : Set (Chart ℝ b n) := N ∩ {y | z i.val y ≠ z j.val y}
  have hc (l : ↥S.val) : ContinuousOn (z l.val) N :=
    (cf31GraftPath_contDiffOnOrder31 (Z l.val) (smoothZ l.val l.property)).continuousOn
  have ho : IsOpen V :=
    ((hc i).prodMk (hc j)).isOpen_inter_preimage hN
      (isClosed_eq (continuous_fst : Continuous (Prod.fst : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ))
        continuous_snd).isOpen_compl
  refine ⟨V,ho,⟨hy₀,hij⟩,Set.inter_subset_left,?_⟩
  intro y hy hp
  let L : List CF31MagnifyingStep := c.map (fun q => (q.1 y,q.2 y))
  have hL : 0 < cf31GraftScale L := cf31ARRTWGraftScale_pos31 L (by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨B,hB,rfl⟩ := mem f hf
    exact hp B hB)
  have hread (l : ↥S.val) :
      cf31ARRTWOriginalGraftedPoints31 F a y l.val = cf31GraftPath L (z l.val y) := by
    unfold cf31ARRTWOriginalGraftedPoints31 cf31ARRTWGraftTailValue31
    rw [read l.val l.property,List.map_append]
    exact cf31GraftPath_append31 L ((Z l.val).map (fun q => (q.1 y,q.2 y))) 0
  refine ⟨i,j,?_⟩
  intro e
  have d := cf31GraftPath_sub31 L (z i.val y) (z j.val y)
  rw [← hread i,← hread j,e,sub_self] at d
  exact hy.2 (sub_eq_zero.mp ((smul_eq_zero.mp d.symm).resolve_left hL.ne'))

theorem cf31ARRTWOriginalGraftedPoints_injectiveNear31 {k : WithTop ℕ∞}
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (smooth : ∀ B ∈ F, ContDiffOn ℝ k (a B).1 N ∧ ContDiffOn ℝ k (a B).2 N)
    (active : ∀ B ∈ F, 1 < B.card → B ≠ Finset.univ → (a B).2 y₀ = 0)
    (apart : ∀ B ∈ F, ∀ C ∈ cf31ARRTWOriginalChildren31 F B,
      ∀ D ∈ cf31ARRTWOriginalChildren31 F B, C ≠ D → (a C).1 y₀ ≠ (a D).1 y₀) :
    ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      ∀ y ∈ O, (∀ B ∈ F, 0 < (a B).2 y) →
        Function.Injective (cf31ARRTWOriginalGraftedPoints31 F a y) := by
  classical
  let R := CF31ARRTWRetainedSubset31 b n
  have h (S : R) := cf31ARRTWOriginalGrafted_eqPairFactor31
    F root singletons laminar N hN y₀ hy₀ a smooth active apart S
  let O (S : R) := Classical.choose (h S)
  have spec (S : R) := Classical.choose_spec (h S)
  refine ⟨N ∩ ⋂ S : R, O S,hN.inter (isOpen_iInter_of_finite (fun S => (spec S).1)),
    ⟨hy₀,Set.mem_iInter.mpr (fun S => (spec S).2.1)⟩,Set.inter_subset_left,?_⟩
  intro y hy hp i j e
  by_contra hne
  let S : R := ⟨{i,j},by simp [hne]⟩
  have hc : ∀ l : ↥S.val, cf31ARRTWOriginalGraftedPoints31 F a y l.val =
      cf31ARRTWOriginalGraftedPoints31 F a y i := by
    intro l
    have hl : l.val = i ∨ l.val = j := by simpa only [S,Finset.mem_insert,Finset.mem_singleton] using l.property
    rcases hl with hl | hl
    · exact congrArg _ hl
    · exact (congrArg (cf31ARRTWOriginalGraftedPoints31 F a y) hl).trans e.symm
  obtain ⟨I,J,ne⟩ := (spec S).2.2.2 y (Set.mem_iInter.mp hy.2 S) hp
  exact ne ((hc I).trans (hc J).symm)

#print axioms cf31ARRTWOriginalGraftedPoints_injectiveNear31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
