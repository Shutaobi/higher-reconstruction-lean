import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalMaximalChildFibre31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChartRatioCenter31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafTailChild31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWShapeNeighborhood31
import Batteries.Tactic.OpenPrivate

/-! Exact center read of the original de-magnified leaf tail.
The value is the native factor coordinate, not an auxiliary
graft point identified by a chart-equivalence hypothesis.
All original nonsingleton child scales vanish at the center;
singletons have no subsequent tail at all. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWChildCenterIn_constant31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChartRatioCenter31

variable {b n : ℕ}

theorem cf31ARRTWActualCanonicalTail_centerRead31
    (w : CF31ARRTWEllipsoidProduct31 b n) (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w) (i : ↥B.val)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n) (y₀ : Chart ℝ b n)
    (means : ∀ C (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w) B.val),
      (a C).1 y₀ = cf31ARRTWChildCenterIn31 B C
        (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1 w)
    (active : ∀ C ∈ cf31ARRTWCanonicalNestedFamily31 w, 1 < C.card → C ≠ Finset.univ → (a C).2 y₀ = 0) :
    cf31ARRTWGraftTailValue31
      ((cf31ARRTWOriginalLeafTail31 (cf31ARRTWCanonicalNestedFamily31 w) B.val i).map a) y₀ =
        (w B).val i := by
  classical
  let F := cf31ARRTWCanonicalNestedFamily31 w
  let C := cf31ARRTWCollisionChild31 w B i
  have hC : C ∈ cf31ARRTWOriginalChildren31 F B.val :=
    cf31ARRTWCanonicalChild_memMaximal31 w B hB i
  have hc := cf31ARRTWOriginalChildren_proper31 F B.val C hC
  have hi : i.val ∈ C := (cf31ARRTWCollisionChild_mem31 w B i i).mpr rfl
  have hz : cf31ARRTWChildCenterIn31 B C hc.2.1 w = (w B).val i := by
    apply cf31ARRTWChildCenterIn_constant31 B C hc.2.1 ⟨i.val,hi⟩ w
    intro j
    exact (cf31ARRTWCollisionChild_mem31 w B i ⟨j.val,hc.2.1 j.property⟩).mp j.property
  have sign : (a C).1 y₀ = (w B).val i := (means C hC).trans hz
  obtain ⟨l,e,term⟩ := cf31ARRTWOriginalLeafTail_startsAtChild31 F B.val C i hC hi
    (fun X hX Y hY => cf31ARRTWCanonicalNestedFamily_laminar31 w X Y hX hY)
  change cf31ARRTWGraftTailValue31 ((cf31ARRTWOriginalLeafTail31 F B.val i).map a) y₀ = _
  rw [e]
  unfold cf31ARRTWGraftTailValue31
  simp only [List.map_cons,cf31GraftPath]
  rcases term with hsize | hend
  · have hroot : C ≠ Finset.univ := by
      intro he
      exact hc.2.2 (he.symm ▸ Finset.subset_univ B.val)
    rw [active C hc.1 hsize hroot,zero_smul,add_zero,sign]
  · rw [hend,List.map_nil,List.map_nil]
    change (a C).1 y₀ + (a C).2 y₀ • (0 : ℝ × ℝ) = (w B).val i
    rw [smul_zero,add_zero,sign]

#print axioms cf31ARRTWActualCanonicalTail_centerRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
