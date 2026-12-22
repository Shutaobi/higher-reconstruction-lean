import HigherReconstruction.HR67VdBChosenCornerProjectors
import Mathlib.Algebra.Module.Submodule.Range

/-! Explicit inverse corner decomposition of the same chosen generator
space with its two split vertex actions. All entries are cut inside X;
assembly is a finite double sum in X. No path algebra or completed
model is an input to this finite inverse. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical BigOperators

universe u
variable {k I X : Type u} [Field k] [AddCommGroup X] [Module k X]
  (L R : (I → k) →ₐ[k] Module.End k X)

def vdBChosenCorner (i j : I) : Submodule k X :=
  LinearMap.range (vdBCornerProjection L R i j)

def vdBChosenCornerCut (i j : I) : X →ₗ[k] ↥(vdBChosenCorner L R i j) :=
  (vdBCornerProjection L R i j).codRestrict _ fun x => ⟨x, rfl⟩

theorem vdBChosenCornerCut_val (i j : I) (x : X) :
    (vdBChosenCornerCut L R i j x).val = vdBCornerProjection L R i j x := rfl

variable (comm : ∀ s t : I → k, Commute (L s) (R t))

include comm in
theorem vdBChosenCorner_project (i j a b : I) (z : vdBChosenCorner L R a b) :
    vdBCornerProjection L R i j z.val = if i = a ∧ j = b then z.val else 0 := by
  have hz : z.val ∈ LinearMap.range (vdBCornerProjection L R a b) := z.property
  obtain ⟨x, hx⟩ := hz
  rw [← hx]
  change (vdBCornerProjection L R i j * vdBCornerProjection L R a b) x =
    if i = a ∧ j = b then vdBCornerProjection L R a b x else 0
  rw [vdBCornerProjection_product L R comm]
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [h]

section Finite
variable [Fintype I]

/-- The four corner projections for two vertices, and the same construction
for any finite labelled split algebra, without an equality assumption. -/
def vdBChosenCornerDecomp : X ≃ₗ[k] (∀ i j : I, vdBChosenCorner L R i j) where
  toFun x i j := vdBChosenCornerCut L R i j x
  invFun z := ∑ i : I, ∑ j : I, (z i j).val
  left_inv x := by
    change (∑ i : I, ∑ j : I, vdBCornerProjection L R i j x) = x
    have h := congrArg (fun f : Module.End k X => f x) (vdBCornerProjection_sum L R)
    change (∑ i : I, ∑ j : I, vdBCornerProjection L R i j) x = x at h
    simpa only [LinearMap.sum_apply] using h
  right_inv z := by
    funext i j
    apply Subtype.ext
    change vdBCornerProjection L R i j (∑ a : I, ∑ b : I, (z a b).val) = (z i j).val
    simp only [map_sum, vdBChosenCorner_project L R comm]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact (h (Finset.mem_univ j)).elim
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      simp [Ne.symm ha]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  map_add' x y := by
    funext i j
    exact map_add (vdBChosenCornerCut L R i j) x y
  map_smul' c x := by
    funext i j
    exact map_smul (vdBChosenCornerCut L R i j) c x

theorem vdBChosenCornerDecomp_inverse_sum (z : ∀ i j : I, vdBChosenCorner L R i j) :
    (vdBChosenCornerDecomp L R comm).symm z = ∑ i : I, ∑ j : I, (z i j).val := rfl

theorem vdBChosenCornerDecomp_both_actions (s t : I → k) (x : X) (i j : I) :
    ((vdBChosenCornerDecomp L R comm (L s (R t x))) i j).val =
      (s i * t j) • ((vdBChosenCornerDecomp L R comm x) i j).val :=
  congrArg (fun f : Module.End k X => f x) (vdBCornerProjection_actions L R comm i j s t)

end Finite

#print axioms vdBChosenCorner_project
#print axioms vdBChosenCornerDecomp
#print axioms vdBChosenCornerDecomp_inverse_sum
#print axioms vdBChosenCornerDecomp_both_actions
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
