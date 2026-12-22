import Mathlib.Order.Fin.Basic

/-! Punctured simplices are nonempty and connected through their centers.
This is the actual constant-horn calculation, without importing a chosen
MC space.  A section is just a dependent family of elements, and the
only compatibility needed is evaluation at vertices (a consequence of
naturality).  The n+1 indexing includes n=0, i.e. both one-horns. -/
namespace HigherReconstruction.HRForms.HornCore
variable {n m : ℕ} {C : Type}

abbrev D (n m : ℕ) := Fin (n+1) →o Fin (m+1)

def Miss (i : Fin (n+2)) (t : D m (n+1)) : Prop :=
  ∃ j, j ≠ i ∧ ∀ a, t a ≠ j

def pt (a : Fin (n+1)) : D 0 n := OrderHom.const _ a

def segment (a b : Fin (n+1)) (h : a ≤ b) : D 1 n where
  toFun j := if j = 0 then a else b
  monotone' := by
    intro i j hij
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp only [if_pos hi,if_pos hj,le_refl]
      · simp only [if_pos hi,if_neg hj]
        exact h
    · have hj : j ≠ 0 := fun e => hi (le_antisymm (hij.trans (le_of_eq e)) (Fin.zero_le _))
      simp only [if_neg hi,if_neg hj,le_refl]

theorem center (i : Fin (n+2)) : Miss i (pt i) := by
  obtain ⟨j,h⟩ := exists_ne i
  exact ⟨j,h,fun _ => Ne.symm h⟩

theorem on_vertex {i : Fin (n+2)} {t : D m (n+1)} (h : Miss i t)
    (a : Fin (m+1)) : Miss i (pt (t a)) := by
  obtain ⟨j,hji,hj⟩ := h
  exact ⟨j,hji,fun _ => hj a⟩

theorem in_segment {a b j i : Fin (n+2)} (h : a ≤ b) (hji : j ≠ i)
    (ha : a ≠ j) (hb : b ≠ j) : Miss i (segment a b h) := by
  refine ⟨j,hji,?_⟩
  intro x
  change (if x = 0 then a else b) ≠ j
  split <;> assumption

abbrev Family (C : Type) (i : Fin (n+2)) :=
  ∀ m (t : D m (n+1)), Miss i t → C

def VertexLaw {i : Fin (n+2)} (s : Family C i) : Prop :=
  ∀ {m : ℕ} (t : D m (n+1)) (ht : Miss i t) (a : Fin (m+1)),
    s m t ht = s 0 (pt (t a)) (on_vertex ht a)

variable {i : Fin (n+2)} (s : Family C i)

theorem on_segment (law : VertexLaw s) {a b : Fin (n+2)} (h : a ≤ b)
    (ht : Miss i (segment a b h)) (ha : Miss i (pt a)) (hb : Miss i (pt b)) :
    s 0 (pt a) ha = s 0 (pt b) hb :=
  (law (segment a b h) ht 0).symm.trans (law (segment a b h) ht 1)

theorem to_center (law : VertexLaw s) {a : Fin (n+2)} (ha : Miss i (pt a)) :
    s 0 (pt i) (center i) = s 0 (pt a) ha := by
  obtain ⟨j,hji,haj⟩ := ha
  rcases le_total i a with h|h
  · exact on_segment s law h (in_segment h hji (Ne.symm hji) (haj 0)) (center i) ⟨j,hji,haj⟩
  · exact (on_segment s law h (in_segment h hji (haj 0) (Ne.symm hji)) ⟨j,hji,haj⟩ (center i)).symm

theorem fill (law : VertexLaw s) :
    ∃ c : C, ∀ m (t : D m (n+1)) (ht : Miss i t), c = s m t ht := by
  refine ⟨s 0 (pt i) (center i),?_⟩
  intro m t ht
  exact (to_center s law (on_vertex ht 0)).trans (law t ht 0).symm

theorem unique (law : VertexLaw s) :
    ∃! c : C, ∀ m (t : D m (n+1)) (ht : Miss i t), c = s m t ht := by
  obtain ⟨c,h⟩ := fill s law
  exact ⟨c,h,fun d hd => (hd 0 (pt i) (center i)).trans (h 0 (pt i) (center i)).symm⟩

#print axioms center
#print axioms on_vertex
#print axioms in_segment
#print axioms on_segment
#print axioms to_center
#print axioms fill
#print axioms unique
end HigherReconstruction.HRForms.HornCore
