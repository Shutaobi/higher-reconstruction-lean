import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Set.Countable

/-! # Countable descent: a single field of definition
All coefficient choices will be combined *before* adjoining, so the
resulting embeddings on the two ends of the comparison agree by design. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small
universe u v
variable {k : Type u} [Field k]

def steps (s : Set k) : ℕ → Set k
  | 0 => insert 0 (insert 1 s)
  | n+1 =>
    let t := steps s n
    t ∪ ((fun x => -x) '' t ∪ ((fun x => x⁻¹) '' t ∪
      (Set.image2 (· + ·) t t ∪ Set.image2 (· * ·) t t)))

theorem steps_countable {s : Set k} (h : s.Countable) (n) :
    (steps s n).Countable := by
  induction n with
  | zero => exact (h.insert 1).insert 0
  | succ n ih =>
    exact ih.union ((ih.image _).union ((ih.image _).union
      ((ih.image2 ih _).union (ih.image2 ih _))))

theorem increasing (s : Set k) : Monotone (steps s) := by
  apply monotone_nat_of_le_succ
  exact fun _ _ h => Or.inl h

def field (s : Set k) : Subfield k where
  carrier := ⋃ n, steps s n
  zero_mem' := Set.mem_iUnion.mpr ⟨0, Set.mem_insert _ _⟩
  one_mem' := Set.mem_iUnion.mpr ⟨0, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  neg_mem' := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i+1, Or.inr (Or.inl ⟨x,hi,rfl⟩)⟩
  inv_mem' := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i+1, Or.inr (Or.inr (Or.inl ⟨x,hi,rfl⟩))⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max i j+1, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x,increasing s (le_max_left i j) hi,y,increasing s (le_max_right i j) hj,rfl⟩)))⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max i j+1, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨x,increasing s (le_max_left i j) hi,y,increasing s (le_max_right i j) hj,rfl⟩)))⟩

theorem contains (s : Set k) : s ⊆ (field s : Set k) :=
  fun _ hx => Set.mem_iUnion.mpr ⟨0,Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ hx)⟩

theorem count {s : Set k} (hs : s.Countable) : Countable (field s) :=
  Set.countable_iUnion (steps_countable hs)

/-- A uniform property over *all* subfields containing a countable set.
This avoids any assumption that separately chosen witnesses are compatible. -/
def Cover (Q : Subfield k → Prop) : Prop :=
  ∃ s : Set k, s.Countable ∧ ∀ L : Subfield k, s ⊆ (L : Set k) → Q L

namespace Cover
variable {Q R : Subfield k → Prop}
theorem get (h : Cover Q) : ∃ L : Subfield k, Countable L ∧ Q L := by
  obtain ⟨s,hs,q⟩ := h
  exact ⟨field s,count hs,q _ (contains s)⟩

theorem both (h : Cover Q) (g : Cover R) : Cover (fun L => Q L ∧ R L) := by
  obtain ⟨s,hs,q⟩ := h
  obtain ⟨t,ht,r⟩ := g
  exact ⟨s∪t,hs.union ht,fun L a =>
    ⟨q L (fun _ x => a (Or.inl x)),r L (fun _ x => a (Or.inr x))⟩⟩

theorem all {ι : Type v} [Countable ι] {P : ι → Subfield k → Prop}
    (h : ∀ i, Cover (P i)) : Cover (fun L => ∀ i, P i L) := by
  choose s c h' using h
  exact ⟨⋃ i, s i,Set.countable_iUnion c,fun L a i =>
    h' i L (fun _ x => a (Set.mem_iUnion.mpr ⟨i,x⟩))⟩

theorem imp (h : Cover Q) (f : ∀ L, Q L → R L) : Cover R := by
  obtain ⟨s,hs,q⟩ := h
  exact ⟨s,hs,fun L hL => f L (q L hL)⟩

theorem value (x : k) : Cover (fun L => x ∈ L) :=
  ⟨{x},Set.countable_singleton x,fun _ h => h rfl⟩
end Cover

/-- External field input, used only after simultaneous descent. The intended K
is ℂ: compare Stacks 030F, 09GK, 09GU. No embedding k → K is required. -/
def Universal (k : Type u) (K : Type v) [Field k] [Field K] : Prop :=
  ∀ L : Subfield k, Countable L → Nonempty (L →+* K)

#print axioms Cover.get
#print axioms Cover.all
end HigherReconstruction.ContactDescent.Small

