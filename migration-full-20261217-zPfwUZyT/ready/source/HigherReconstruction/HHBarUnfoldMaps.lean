import HigherReconstruction.HHBarUnfoldBase
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Enumerating every ordered partition and insertion site commutes with a
label change even when the labels have forgotten their periods. No injectivity
of the label change and no uniqueness of the projected sites are assumed. -/

def siteMap (π : A → B) (s : ThreePieces A) : ThreePieces B :=
  (s.1.map π,s.2.1.map π,s.2.2.map π)

theorem cuts_map (π : A → B) (w : List A) :
    cuts (w.map π) = (cuts w).map (List.map (List.map π)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, cuts_cons, cuts_cons, ih, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    cases p <;> rfl

theorem splits_map (π : A → B) (w : List A) :
    splits (w.map π) = (splits w).map fun lr => (lr.1.map π,lr.2.map π) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, splits, splits, ih, List.map_cons, List.map_map, List.map_map]
    rfl

theorem sites_map (π : A → B) (w : List A) :
    insertionSites (w.map π) = (insertionSites w).map (siteMap π) := by
  rw [insertionSites, insertionSites, splits_map, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  rintro ⟨l,r⟩ _
  simp only [splits_map, List.filter_map, List.map_map]
  have e : ((fun t : List B × List B => !t.1.isEmpty) ∘
      fun lr : List A × List A => (lr.1.map π,lr.2.map π)) = fun lr => !lr.1.isEmpty := by
    funext lr
    rcases lr with ⟨s,t⟩
    cases s <;> rfl
  rw [e]
  rfl

theorem mapped_sum {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (D : V →ₗ[k] W) (L : List A) (F : A → V) (G : A → W) (r : k)
    (e : ∀ a ∈ L, D (F a) = r • G a) : D (L.map F).sum = r • (L.map G).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add,
      e a List.mem_cons_self, ih (fun b hb => e b (List.mem_cons_of_mem a hb)), smul_add]

#print axioms sites_map
#print axioms cuts_map
end HigherReconstruction.Characteristic.Unfold
