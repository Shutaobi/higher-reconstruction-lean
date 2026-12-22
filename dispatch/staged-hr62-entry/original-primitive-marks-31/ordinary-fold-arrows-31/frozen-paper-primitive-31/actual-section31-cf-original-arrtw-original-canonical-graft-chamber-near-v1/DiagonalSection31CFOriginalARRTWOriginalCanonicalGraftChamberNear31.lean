import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalChamberComparisons31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualCanonicalTailCenterRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalGraftedOrderNear31

/-! The ordered real chamber of the actual strict graft of a native
canonical chart. Every ground order and upper/reflected separation
comes from its own actual retained factor, after removing the true
common prefix. The strict chart shrinks once for all original labels.
No hypothesized ambient ordering and no extra singleton radial variable. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalCanonicalGraftChamberNear31 {k : WithTop ℕ∞}
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (smooth : ∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀, ContDiffOn ℝ k (a T).1 N ∧ ContDiffOn ℝ k (a T).2 N)
    (means : ∀ (B : CF31ARRTWRetainedSubset31 b n) (_ : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
      C (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) B.val),
      (a C).1 y₀ = cf31ARRTWChildCenterIn31 B C
        (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1 w₀)
    (active : ∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀, 1 < T.card →
      T ≠ Finset.univ → (a T).2 y₀ = 0) :
    ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      ∀ y ∈ O, (∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀, 0 < (a T).2 y) →
        let p := cf31ARRTWOriginalGraftedPoints31 (cf31ARRTWCanonicalNestedFamily31 w₀) a y
        (∀ i : Fin (b+1), (p (.inr (.inl i))).2 < (p (.inl i)).2) ∧
          StrictMono (fun j : Fin n => (p (.inr (.inr j))).1) := by
  classical
  let F := cf31ARRTWCanonicalNestedFamily31 w₀
  let good (y : Chart ℝ b n) := ∀ T ∈ F, 0 < (a T).2 y
  let p := cf31ARRTWOriginalGraftedPoints31 F a
  have laminar (X : Finset (CFDoubleLabels31 b n)) (hX : X ∈ F)
      (Y : Finset (CFDoubleLabels31 b n)) (hY : Y ∈ F) :
      X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y := cf31ARRTWCanonicalNestedFamily_laminar31 w₀ X Y hX hY
  have read (B : CF31ARRTWRetainedSubset31 b n) (hB : B.val ∈ F) (i : ↥B.val) :
      cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafTail31 F B.val i).map a) y₀ =
        (w₀ B).val i := cf31ARRTWActualCanonicalTail_centerRead31 w₀ B hB i a y₀ (means B hB) active
  have hAir (i : Fin (b+1)) :
      ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
        ∀ y ∈ O, good y → (p y (.inr (.inl i))).2 < (p y (.inl i)).2 := by
    obtain ⟨B,hB,hi,hj,cmp⟩ := cf31ARRTWCanonicalAerialComparison31 w₀ hw₀ i
    let l : ↥B.val := ⟨.inr (.inl i),hi⟩
    let r : ↥B.val := ⟨.inl i,hj⟩
    have h : (cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafTail31 F B.val l).map a) y₀).2 <
        (cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafTail31 F B.val r).map a) y₀).2 := by
      rw [read B hB l,read B hB r]
      exact cmp
    exact cf31ARRTWOriginalGraftedOrderNear31 true F laminar B.val hB l r N hN y₀ hy₀ a smooth h
  let J := {q : Fin n × Fin n // q.1 < q.2}
  have hReal (q : J) :
      ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
        ∀ y ∈ O, good y → (p y (.inr (.inr q.val.1))).1 < (p y (.inr (.inr q.val.2))).1 := by
    obtain ⟨B,hB,hi,hj,cmp⟩ := cf31ARRTWCanonicalGroundComparison31 w₀ hw₀ q.val.1 q.val.2 q.property
    let l : ↥B.val := ⟨.inr (.inr q.val.1),hi⟩
    let r : ↥B.val := ⟨.inr (.inr q.val.2),hj⟩
    have h : (cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafTail31 F B.val l).map a) y₀).1 <
        (cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafTail31 F B.val r).map a) y₀).1 := by
      rw [read B hB l,read B hB r]
      exact cmp
    exact cf31ARRTWOriginalGraftedOrderNear31 false F laminar B.val hB l r N hN y₀ hy₀ a smooth h
  let P (i : Fin (b+1)) := Classical.choose (hAir i)
  let R (q : J) := Classical.choose (hReal q)
  have hP (i : Fin (b+1)) := Classical.choose_spec (hAir i)
  have hR (q : J) := Classical.choose_spec (hReal q)
  let O := N ∩ ((⋂ i, P i) ∩ ⋂ j, R j)
  have hO : IsOpen O := hN.inter
    ((isOpen_iInter_of_finite (fun i => (hP i).1)).inter (isOpen_iInter_of_finite (fun j => (hR j).1)))
  have hyO : y₀ ∈ O := ⟨hy₀,Set.mem_iInter.mpr (fun i => (hP i).2.1),
    Set.mem_iInter.mpr (fun j => (hR j).2.1)⟩
  refine ⟨O,hO,hyO,Set.inter_subset_left,?_⟩
  intro y hy hgood
  refine ⟨fun i => (hP i).2.2.2 y (Set.mem_iInter.mp hy.2.1 i) hgood,?_⟩
  intro i j hij
  let q : J := ⟨(i,j),hij⟩
  exact (hR q).2.2.2 y (Set.mem_iInter.mp hy.2.2 q) hgood

#print axioms cf31ARRTWOriginalCanonicalGraftChamberNear31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
