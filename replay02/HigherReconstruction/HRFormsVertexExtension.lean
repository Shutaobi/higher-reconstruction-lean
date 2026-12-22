import HigherReconstruction.HRFormsHornCore

/-! The discrete test can be built from vertices. No type of simplicial
sets is defined here: X and pull are the components of the existing one.
For any edge-compatible function on its vertices the extension into a
constant target is automatic, and unique. -/
namespace HigherReconstruction.HRForms.HornCore
variable {X : ℕ → Type} {C : Type}
variable (pull : ∀ {n m}, D n m → X m → X n)

def Flat (g : X 0 → C) : Prop :=
  ∀ y : X 1, g (pull (pt 1) y) = g (pull (pt 0) y)

def Natural (f : ∀ n, X n → C) : Prop :=
  ∀ {n m} (t : D n m) (x : X m), f n (pull t x) = f m x

def extend (g : X 0 → C) (n : ℕ) (x : X n) : C :=
  g (pull (pt 0) x)

variable (comp : ∀ {i j l} (u : D i j) (v : D j l) (x : X l),
  pull u (pull v x) = pull (v.comp u) x)
variable {g : X 0 → C}

include comp in
theorem edge_eq (hg : Flat pull g) {n : ℕ} (x : X n) (a b : Fin (n+1)) (h : a ≤ b) :
    g (pull (pt b) x) = g (pull (pt a) x) := by
  have e := hg (pull (segment a b h) x)
  exact (congrArg g (comp (pt 1) (segment a b h) x)).symm.trans
    (e.trans (congrArg g (comp (pt 0) (segment a b h) x)))

include comp in
theorem natural_extend (hg : Flat pull g) : Natural pull (extend pull g) := by
  intro n m t x
  change g (pull (pt 0) (pull t x)) = g (pull (pt 0) x)
  rw [comp]
  exact edge_eq pull comp hg x 0 (t 0) (Fin.zero_le _)

theorem at_point (identity : ∀ x : X 0, pull OrderHom.id x = x) :
    extend pull g 0 = g := by
  have h : pt (0:Fin (0+1)) = OrderHom.id := by
    apply OrderHom.ext
    funext x
    apply Fin.ext
    change (0:ℕ) = x.val
    exact le_antisymm (Nat.zero_le _) (Nat.le_of_lt_succ x.isLt)
  funext x
  rw [extend,h,identity]

theorem determined {f : ∀ n, X n → C} (hf : Natural pull f) :
    f = extend pull (f 0) := by
  funext n x
  exact (hf (pt 0) x).symm

include comp in
theorem extension_iff (identity : ∀ x : X 0, pull OrderHom.id x = x) :
    Flat pull g ↔ ∃! f : ∀ n, X n → C, f 0 = g ∧ Natural pull f := by
  constructor
  · intro hg
    refine ⟨extend pull g,⟨at_point pull identity,natural_extend pull comp hg⟩,?_⟩
    rintro f ⟨he,hf⟩
    exact (determined pull hf).trans (congrArg (extend pull) he)
  · rintro ⟨f,⟨e,hf⟩,_⟩ x
    rw [← e]
    exact (hf (pt 1) x).trans (hf (pt 0) x).symm

#print axioms edge_eq
#print axioms natural_extend
#print axioms at_point
#print axioms determined
#print axioms extension_iff
end HigherReconstruction.HRForms.HornCore
