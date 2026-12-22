import HigherReconstruction.GZCore

/-!
# Restriction of tagged noncommutative coefficients
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {X : Type u}

/-- A restricted series lives on a subalphabet. Coefficients outside
its image are zero, not obtained by deleting individual letters. -/
def read (tag : X → J) (F : List X → k) (u : List J) : k :=
  if h : ∃ w : List X, w.map tag = u then F h.choose else 0

theorem read_map {tag : X → J} (hi : Function.Injective tag)
    (F : List X → k) (w : List X) : read tag F (w.map tag) = F w := by
  have h : ∃ t : List X, t.map tag = w.map tag := ⟨_,rfl⟩
  rw [read,dif_pos h]
  exact congrArg F ((List.map_injective_iff.mpr hi) h.choose_spec)

theorem read_out (tag : X → J) (F : List X → k) (u : List J)
    (h : ¬∃ w : List X, w.map tag = u) : read tag F u = 0 := dif_neg h

theorem erase_value (keep : X → Prop) [DecidablePred keep] (f : Poly k X) (w : List X) :
    eraseBad keep k f w = if Good keep w then f w else 0 := by
  induction f using word_ind with
  | one u =>
    rw [erase_word]
    by_cases he : u = w
    · subst u;split <;> rfl
    · have hz : word k u w = 0 := Finsupp.single_eq_of_ne (Ne.symm he)
      split <;> simp [hz]
  | zero => simp
  | add _ _ hf hg =>
    rw [map_add,Finsupp.add_apply,hf,hg,Finsupp.add_apply]
    split <;> simp
  | smul _ _ hf =>
    rw [map_smul,Finsupp.smul_apply,hf,Finsupp.smul_apply]
    split <;> simp

theorem read_restrict (tag : X → J) (keep : X → Prop) [DecidablePred keep]
    (hs : ∀ a, survives q e (tag a) ↔ keep a) (p : q.Miss e)
    (F : List X → k) (G : List X → k) (h : ∀ w, Good keep w → F w = G w) :
    read tag F p.val.arrows = read tag G p.val.arrows := by
  unfold read
  split
  · next hw => exact h _ (miss_letters q e tag keep hs p _ hw.choose_spec)
  · rfl

#print axioms read_map
#print axioms erase_value
#print axioms read_restrict
end HigherReconstruction.PCDual.GZ
