import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalGraftedPointsInjective31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafPathSplit31

/-! Signed separation in one fixed original doubled chart.
The comparison is made on the two genuine tails at their actual
separating ancestor, not between collapsed positions in the root.
Strict positivity of the common radial prefix propagates the
specified signed scalar gap into the open half-plane chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalGraftedOrderNear31 {k : WithTop ℕ∞} (vertical : Bool)
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (B : Finset (CFDoubleLabels31 b n)) (hB : B ∈ F) (i j : ↥B)
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (smooth : ∀ T ∈ F, ContDiffOn ℝ k (a T).1 N ∧ ContDiffOn ℝ k (a T).2 N)
    (order : let c (z : ℝ × ℝ) := if vertical then z.2 else z.1
      c (cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafTail31 F B i).map a) y₀) <
        c (cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafTail31 F B j).map a) y₀)) :
    ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      ∀ y ∈ O, (∀ T ∈ F, 0 < (a T).2 y) →
        let c (z : ℝ × ℝ) := if vertical then z.2 else z.1
        c (cf31ARRTWOriginalGraftedPoints31 F a y i.val) <
          c (cf31ARRTWOriginalGraftedPoints31 F a y j.val) := by
  let c (z : ℝ × ℝ) := if vertical then z.2 else z.1
  let tail (l : ↥B) := (cf31ARRTWOriginalLeafTail31 F B l).map a
  let z (l : ↥B) (y : Chart ℝ b n) := cf31ARRTWGraftTailValue31 (tail l) y
  let pre := (cf31ARRTWOriginalCommonPrefix31 F B i).map a
  let O : Set (Chart ℝ b n) := N ∩ {y | c (z i y) < c (z j y)}
  have hZ (l : ↥B) : ContinuousOn (z l) N := by
    have hz : ContDiffOn ℝ k (z l) N := by
      apply cf31GraftPath_contDiffOnOrder31
      intro g hg
      obtain ⟨T,hT,e⟩ := List.mem_map.mp hg
      exact e ▸ (smooth T ((cf31ARRTWOriginalLeafTail_mem31 F B l T).mp hT).1.1)
    exact hz.continuousOn
  have hc : Continuous c := by
    cases vertical
    · exact continuous_fst
    · exact continuous_snd
  have ho : IsOpen O :=
    (((hc.comp_continuousOn (hZ i)).prodMk (hc.comp_continuousOn (hZ j))).isOpen_inter_preimage
      hN (isOpen_lt continuous_fst continuous_snd))
  refine ⟨O,ho,⟨hy₀,order⟩,Set.inter_subset_left,?_⟩
  intro y hy hp
  let L : List CF31MagnifyingStep := pre.map (fun q => (q.1 y,q.2 y))
  have hL₀ : ∀ u ∈ L, 0 < u.2 := by
    intro u hu
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hg
    exact hp T ((cf31ARRTWOriginalCommonPrefix_mem31 F B i T).mp hT).1
  have scale : ∀ M : List CF31MagnifyingStep, (∀ u ∈ M, 0 < u.2) → 0 < cf31GraftScale M := by
    intro M
    induction M with
    | nil => intro _; exact zero_lt_one
    | cons u M ih =>
      intro hM
      exact mul_pos (hM u List.mem_cons_self) (ih (fun a ha => hM a (List.mem_cons_of_mem _ ha)))
  have hread (l : ↥B) :
      cf31ARRTWOriginalGraftedPoints31 F a y l.val = cf31GraftPath L (z l y) := by
    unfold cf31ARRTWOriginalGraftedPoints31 cf31ARRTWGraftTailValue31
    rw [cf31ARRTWOriginalLeafPath_split31 F B hB i l laminar,List.map_append,List.map_append]
    exact cf31GraftPath_append31 L ((tail l).map (fun q => (q.1 y,q.2 y))) 0
  have d := cf31GraftPath_sub31 L (z j y) (z i y)
  rw [← hread i,← hread j] at d
  have ds : c (cf31ARRTWOriginalGraftedPoints31 F a y j.val) -
        c (cf31ARRTWOriginalGraftedPoints31 F a y i.val) =
      cf31GraftScale L * (c (z j y)-c (z i y)) := by
    cases vertical
    · exact congrArg Prod.fst d
    · exact congrArg Prod.snd d
  change c (cf31ARRTWOriginalGraftedPoints31 F a y i.val) <
    c (cf31ARRTWOriginalGraftedPoints31 F a y j.val)
  apply sub_pos.mp
  rw [ds]
  exact mul_pos (scale L hL₀) (sub_pos.mpr hy.2)

#print axioms cf31ARRTWOriginalGraftedOrderNear31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
