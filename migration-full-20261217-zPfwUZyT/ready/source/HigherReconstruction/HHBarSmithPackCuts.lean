import HigherReconstruction.HHBarSmithPackCenter
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Smith
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {k A B I U V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    {α β : I →₀ ℕ}
namespace Pack
/-! Compare *all* ordered cuts with unary and binary vertices.
No cut with more than two blocks contributes to a dg vertex. -/
def pair (f : List A → List A → U) : List (List A) → U
  | [l,r] => f l r
  | _ => 0

theorem pairs (w : List A) (f : List A → List A → U)
    (z : ∀ l r, l = [] ∨ r = [] → f l r = 0) :
    ((cuts w).map (pair f)).sum = chop w f := by
  let ins : List A × List A → List (List A) := fun p => [p.1,p.2]
  let Y := (splits w).toFinset.image ins
  let X := (cuts w).toFinset
  rw [chop,← List.sum_toFinset _ (cuts_nodup w),← List.sum_toFinset _ (splits_nodup w)]
  have e : Y.sum (pair f) = (splits w).toFinset.sum (fun p => f p.1 p.2) := by
    unfold Y
    rw [Finset.sum_image]
    · rfl
    · rintro ⟨l,r⟩ _ ⟨l',r'⟩ _ h
      simpa [ins] using h
  rw [← e]
  refine (Finset.sum_subset (Finset.subset_union_left (s₁:=X) (s₂:=Y)) ?_).trans
    (Finset.sum_subset Finset.subset_union_right ?_).symm
  · intro p hp ne
    obtain ⟨⟨l,r⟩,h,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hp).resolve_left ne)
    refine z l r ?_
    by_contra! h'
    apply ne
    apply List.mem_toFinset.mpr
    apply cuts_exhaustive
    · simpa [ins] using mem_splits.mp (List.mem_toFinset.mp h)
    · intro b hb
      simp only [ins,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl
      · exact h'.1
      · exact h'.2
  · intro p hp ne
    have e := (cut_blocks (List.mem_toFinset.mp ((Finset.mem_union.mp hp).resolve_right ne))).1
    match p with
    | [] | [_] | _::_::_::_ => rfl
    | [l,r] =>
      exfalso
      exact ne (Finset.mem_image.mpr ⟨(l,r),List.mem_toFinset.mpr
        (mem_splits.mpr (by simpa using e)),rfl⟩)

theorem unary_pair (w : List A) (hw : w ≠ []) (x : U) (f : List A → List A → U)
    (z : ∀ l r, l = [] ∨ r = [] → f l r = 0) (g : List (List A) → U)
    (e : ∀ p ∈ cuts w, g p = (if p = [w] then x else 0) + pair f p) :
    ((cuts w).map g).sum = x + chop w f := by
  have m : [w] ∈ cuts w := cuts_exhaustive (by simp) (by simpa)
  rw [List.map_congr_left e,List.sum_map_add,pairs _ f z,← List.sum_toFinset _ (cuts_nodup w)]
  simp [m]

#print axioms pairs
#print axioms unary_pair
end Pack
end HigherReconstruction.Characteristic.Unfold.Smith
