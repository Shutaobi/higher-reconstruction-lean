import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralRetainedPathPacket31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenDoubleReadConfig31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCornerGraftPhaseInstall31

/-! Apply the original corner installer to the actual ARRTW raw
reinsertions, without asking for the retained paths, two separating
leaves, phase extensions, or compact integrals as additional input.
A terminal singleton may use scale 1 (multiplying the final zero);
this is not a radial coordinate of the published chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTW_originalNamedCornerInstall31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (C : Finset (Slot b n)) (N : Set (Chart ℝ b n)) (hN : IsOpen N)
    (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (smooth : ∀ B ∈ F, ContDiffOn ℝ 1 (a B).1 N ∧ ContDiffOn ℝ 1 (a B).2 N)
    (active : ∀ B ∈ F, 1 < B.card → B ≠ Finset.univ → (a B).2 y₀ = 0)
    (apart : ∀ B ∈ F, ∀ J ∈ cf31ARRTWOriginalChildren31 F B,
      ∀ K ∈ cf31ARRTWOriginalChildren31 F B, J ≠ K → (a J).1 y₀ ≠ (a K).1 y₀)
    (raw : {y : (N ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) //
      y.val ∈ cf31A8CornerStrict C} → CF31ARRTWOriginalOpenDouble31 b n)
    (positive : ∀ (y : (N ∩ cf31A8CornerSector C : Set (Chart ℝ b n)))
      (_ : y.val ∈ cf31A8CornerStrict C) (B : Finset (CFDoubleLabels31 b n)) (_ : B ∈ F),
      0 < (a B).2 y.val)
    (graft : ∀ y i, (raw y).val i =
      cf31GraftPath (((cf31ARRTWOriginalLeafPath31 F i).map a).map
        (fun q => (q.1 y.val.val,q.2 y.val.val))) 0)
    (G : Graph b n) :
    ∃ (O : Set (Chart ℝ b n)) (hON : O ⊆ N)
      (κ : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)) → cf31ARRTWOpenEllipsoidClosure31 b n)
      (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ),
      IsOpen O ∧ y₀ ∈ O ∧ Continuous κ ∧
      (∀ (y : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)))
        (hy : y.val ∈ cf31A8CornerStrict C), (κ y).val = cf31ARRTWOpenEllipsoid31
          (cf31ARRTWOriginalOpenDouble_toConfig31
            (raw ⟨⟨y.val,hON y.property.1,y.property.2⟩,hy⟩))) ∧
      ∀ e, ContDiffOn ℝ 1 (Θ e) O ∧
        ∀ y : (O ∩ cf31A8CornerSector C : Set (Chart ℝ b n)),
          Θ e y.val = cf31ARRTWEdgePhase31 G e (κ y).val := by
  classical
  have h (S : CF31ARRTWRetainedSubset31 b n) :=
    cf31ARRTWOriginalRetainedPaths_packet31 F root singletons laminar N y₀ a smooth active apart S
  let c (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose (h S)
  let Z (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose (Classical.choose_spec (h S))
  have spec (S : CF31ARRTWRetainedSubset31 b n) :=
    Classical.choose_spec (Classical.choose_spec (h S))
  let U := fun y => cf31ARRTWOriginalOpenDouble_toConfig31 (raw y)
  let l (S : CF31ARRTWRetainedSubset31 b n) (y : Chart ℝ b n) : List CF31MagnifyingStep :=
    (c S).map (fun q => (q.1 y,q.2 y))
  refine cf31ARRTW_originalCornerGraftPhaseInstall31 C N hN y₀ hy₀ Z
    (fun S => ⟨(spec S).2.2.2,(spec S).2.2.1⟩) U l ?_ ?_ G
  · intro y hy S g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨B,hB,rfl⟩ := (spec S).2.1 f hf
    exact positive y hy B hB
  · intro y hy S i hi
    have e : ((cf31ARRTWOriginalLeafPath31 F i).map a) = c S ++ Z S i :=
      (spec S).1 i hi
    change cf31DoubleOpenPoint (U ⟨y,hy⟩) i = _
    calc
      _ = (raw ⟨y,hy⟩).val i :=
        congrFun (cf31ARRTWOriginalOpenDouble_roundtrip31 (raw ⟨y,hy⟩)) i
      _ = cf31GraftPath (((cf31ARRTWOriginalLeafPath31 F i).map a).map
          (fun q => (q.1 y.val,q.2 y.val))) 0 := graft ⟨y,hy⟩ i
      _ = _ := by rw [e,List.map_append]; rfl

#print axioms cf31ARRTW_originalNamedCornerInstall31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
