import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs

/-! A finite downward-closed carrier of actual bar basis indices.
This is a constructive closure, not a boundedness/finiteness premise. -/
namespace HigherReconstruction.PCTensor.Words

section FiniteClosure
variable {A : Type*} [DecidableEq A] (parent : A → Finset A)

def boothFiniteClosure : ℕ → Finset A → Finset A
  | 0, s => s
  | n+1, s => s ∪ boothFiniteClosure n (s.biUnion parent)

theorem boothFiniteClosure_contains (n : ℕ) (s : Finset A) :
    s ⊆ boothFiniteClosure parent n s := by
  intro a ha
  cases n with
  | zero => exact ha
  | succ n => exact Finset.mem_union.mpr (Or.inl ha)

variable (degree : A → ℕ)
variable (decreases : ∀ a b, b ∈ parent a → degree b < degree a)

include decreases in
theorem boothFiniteClosure_closed (n : ℕ) (s : Finset A)
    (bound : ∀ a ∈ s, degree a ≤ n) :
    ∀ a ∈ boothFiniteClosure parent n s, parent a ⊆ boothFiniteClosure parent n s := by
  induction n generalizing s with
  | zero =>
    intro a ha b hb
    exact False.elim ((Nat.not_lt_zero _) (lt_of_lt_of_le (decreases a b hb) (bound a ha)))
  | succ n ih =>
    intro a ha b hb
    change a ∈ s ∪ boothFiniteClosure parent n (s.biUnion parent) at ha
    change b ∈ s ∪ boothFiniteClosure parent n (s.biUnion parent)
    apply Finset.mem_union.mpr
    right
    rcases Finset.mem_union.mp ha with ha | ha
    · exact boothFiniteClosure_contains parent n _ (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)
    · refine ih _ ?_ a ha hb
      intro c hc
      obtain ⟨x, hx, hcx⟩ := Finset.mem_biUnion.mp hc
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (decreases x c hcx) (bound x hx))

theorem boothFiniteClosure_degree_le (n : ℕ) (s : Finset A)
    (bound : ∀ a ∈ s, degree a ≤ n)
    (hd : ∀ a b, b ∈ parent a → degree b < degree a) :
    ∀ a ∈ boothFiniteClosure parent n s, degree a ≤ n := by
  induction n generalizing s with
  | zero => exact bound
  | succ n ih =>
    intro a ha
    change a ∈ s ∪ boothFiniteClosure parent n (s.biUnion parent) at ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact bound a ha
    · refine Nat.le_succ_of_le (ih _ ?_ a ha)
      intro c hc
      obtain ⟨x,hx,hxc⟩ := Finset.mem_biUnion.mp hc
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (hd x c hxc) (bound x hx))

theorem boothFiniteStages_sup (s t : Finset A)
    (hs : ∀ a ∈ s, parent a ⊆ s) (ht : ∀ a ∈ t, parent a ⊆ t) :
    ∀ a ∈ s ∪ t, parent a ⊆ s ∪ t := by
  intro a ha b hb
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union.mpr (Or.inl (hs a ha hb))
  · exact Finset.mem_union.mpr (Or.inr (ht a ha hb))

end FiniteClosure

section BarRows
variable {R : Type*} [Zero R] {I : ℕ → Type*} [DecidableEq (Sigma I)]
    (rows : ∀ n, I (n+1) → I n →₀ R)

def boothBarParents : Sigma I → Finset (Sigma I)
  | ⟨0, _⟩ => ∅
  | ⟨n+1, i⟩ => (rows n i).support.image (Sigma.mk n)

theorem boothBarParents_decrease (a b : Sigma I) (h : b ∈ boothBarParents rows a) :
    b.1 < a.1 := by
  obtain ⟨n, a⟩ := a
  cases n with
  | zero => simp [boothBarParents] at h
  | succ n =>
    change b ∈ (rows n a).support.image (Sigma.mk n) at h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Nat.lt_succ_self n

def boothBarFiniteStage (s : Finset (Sigma I)) : Finset (Sigma I) :=
  boothFiniteClosure (boothBarParents rows) (s.sup (fun z : Sigma I => z.1)) s

theorem boothBarFiniteStage_contains (s : Finset (Sigma I)) :
    s ⊆ boothBarFiniteStage rows s :=
  boothFiniteClosure_contains _ _ _

theorem boothBarFiniteStage_closed (s : Finset (Sigma I)) :
    ∀ a ∈ boothBarFiniteStage rows s, boothBarParents rows a ⊆ boothBarFiniteStage rows s :=
  boothFiniteClosure_closed _ (fun z : Sigma I => z.1) (boothBarParents_decrease rows) _ _
    (fun _ h => Finset.le_sup h)

#print axioms boothBarFiniteStage_closed
#print axioms boothBarFiniteStage_contains
#print axioms boothFiniteStages_sup
end BarRows
end HigherReconstruction.PCTensor.Words
