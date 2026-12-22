import HigherReconstruction.FixedPhi

/-!
# Reducing first-section zigzags one arrow at a time

The formulas here are for the degree 0 and −1 minimal models. An arrow
has a unary part and a normalized binary correction in target coordinates.
We check composition and reversal, including the binary terms. Only the
per-arrow passage from the actual dg first sections to their minimal
models is needed as input when folding an arbitrary zigzag.
-/

namespace HigherReconstruction.FixedPhi

section Degree

/-- Write s for the sum of input depths (the number of degree −1 inputs).
The output depth must be 0 or 1. Operation / morphism degrees are 2−n
and 1−n, and those of their identities are 3−n and 2−n, respectively.
The last two cases account for all higher identities not supplied by
associativity and the bimodule laws. -/
theorem two_term_degrees (n s : ℕ) :
    (3 ≤ n → s + n ≤ 1 + 2 → n = 3 ∧ s = 0) ∧
    (2 ≤ n → s + n ≤ 1 + 1 → n = 2 ∧ s = 0) ∧
    (4 ≤ n → s + n ≤ 1 + 3 → n = 4 ∧ s = 0) ∧
    (3 ≤ n → s + n ≤ 1 + 2 → n = 3 ∧ s = 0) := by
  omega

end Degree

section Operations

variable {k C D F A B G M N U : Type*} [Field k]
  [CommRing C] [CommRing D] [CommRing F]
  [Ring A] [Ring B] [Ring G] [Algebra k A] [Algebra k B] [Algebra k G]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup U]
  [Module k M] [Module k N] [Module k U]
  [Module C M] [Module D N] [Module F U]
  {a : Actions k C A M} {b : Actions k D B N} {c : Actions k F G U}
  {φ : A ≃ₐ[k] B} {ψ : B ≃ₐ[k] G}

namespace CoefficientEquiv

variable (p : CoefficientEquiv φ a.left a.right b.left b.right)
  (q : CoefficientEquiv ψ b.left b.right c.left c.right)

def symm : CoefficientEquiv φ.symm b.left b.right a.left a.right where
  e := p.e.symm
  left := by
    intro x m
    apply p.e.injective
    rw [p.e.apply_symm_apply, p.left, p.e.apply_symm_apply, φ.apply_symm_apply]
  right := by
    intro m x
    apply p.e.injective
    rw [p.e.apply_symm_apply, p.right, p.e.apply_symm_apply, φ.apply_symm_apply]

def trans : CoefficientEquiv (φ.trans ψ) a.left a.right c.left c.right where
  e := p.e.trans q.e
  left := by
    intro x m
    change q.e (p.e (a.left x m)) = c.left (ψ (φ x)) (q.e (p.e m))
    rw [p.left, q.left]
  right := by
    intro m x
    change q.e (p.e (a.right m x)) = c.right (q.e (p.e m)) (ψ (φ x))
    rw [p.right, q.right]

theorem normal (h : ∀ (r : k) m, p.e (r • m) = r • p.e m)
    {f : A → A → M} (hf : Normal2 k f) : Normal2 k (p.push2 f) := by
  constructor <;> intros <;>
    simp only [push2, map_add, map_one, map_zero, map_smul,
      hf.add1, hf.add2, hf.smul1, hf.smul2, hf.one1, hf.one2, h]

theorem symm_kcomm (h : ∀ (r : k) m, p.e (r • m) = r • p.e m) (r : k) (n : N) :
    p.symm.e (r • n) = r • p.symm.e n := by
  apply p.e.injective
  change p.e (p.e.symm (r • n)) = p.e (r • p.e.symm n)
  rw [h, p.e.apply_symm_apply, p.e.apply_symm_apply]

theorem push_sub (g g' : A → A → A → M) :
    p.push3 (g - g') = p.push3 g - p.push3 g' := by
  funext x y z
  simp only [push3, Pi.sub_apply, map_sub]

theorem symm_push (g : A → A → A → M) : p.symm.push3 (p.push3 g) = g := by
  funext x y z
  change p.e.symm (p.e (g (φ.symm (φ x)) (φ.symm (φ y)) (φ.symm (φ z)))) = g x y z
  rw [p.e.symm_apply_apply, φ.symm_apply_apply, φ.symm_apply_apply, φ.symm_apply_apply]

theorem trans_push (g : A → A → A → M) :
    q.push3 (p.push3 g) = (p.trans q).push3 g := rfl

end CoefficientEquiv

theorem Normal2.add {f g : A → A → M} (hf : Normal2 k f) (hg : Normal2 k g) :
    Normal2 k (f + g) := by
  constructor <;> intros <;> simp only [Pi.add_apply, hf.add1, hf.add2,
    hg.add1, hg.add2, hf.smul1, hf.smul2, hg.smul1, hg.smul2, smul_add,
    hf.one1, hf.one2, hg.one1, hg.one2, add_zero]
  · abel
  · abel

theorem Normal2.neg {f : A → A → M} (hf : Normal2 k f) :
    Normal2 k (-f) := by
  constructor <;> intros <;> simp only [Pi.neg_apply, hf.add1, hf.add2, hf.smul1,
    hf.smul2, smul_neg, hf.one1, hf.one2, neg_zero, neg_add]

theorem Actions.d2_add (a : Actions k C A M) (f g : A → A → M) :
    d2 a.left a.right (f + g) = d2 a.left a.right f + d2 a.left a.right g := by
  funext x y z
  simp only [d2, left, right, Pi.add_apply, map_add, LinearMap.add_apply]
  abel

theorem Actions.d2_neg (a : Actions k C A M) (f : A → A → M) :
    d2 a.left a.right (-f) = -d2 a.left a.right f := by
  funext x y z
  simp only [d2, left, right, Pi.neg_apply, map_neg, LinearMap.neg_apply]
  abel

variable [SMulCommClass C k M] [SMulCommClass D k N] [SMulCommClass F k U]
  {x : a.cycles} {y : b.cycles} {z : c.cycles}

namespace FirstIso

def refl (x : a.cycles) : FirstIso x x where
  h0 := AlgEquiv.refl
  unary := { e := AddEquiv.refl M, left := fun _ _ ↦ rfl, right := fun _ _ ↦ rfl }
  kcomm := fun _ _ ↦ rfl
  binary := 0
  normal := by constructor <;> intros <;> simp
  arity3 := by
    change d2 a.left a.right 0 = x.val - x.val
    funext i j l
    simp [d2, Actions.left, Actions.right]

def symm (f : FirstIso x y) : FirstIso y x where
  h0 := f.h0.symm
  unary := f.unary.symm
  kcomm := f.unary.symm_kcomm f.kcomm
  binary := -(f.unary.symm.push2 f.binary)
  normal := (f.unary.symm.normal (f.unary.symm_kcomm f.kcomm) f.normal).neg
  arity3 := by
    rw [a.d2_neg, ← f.unary.symm.push_d2, f.arity3, f.unary.symm.push_sub,
      f.unary.symm_push, neg_sub]

def trans (f : FirstIso x y) (g : FirstIso y z) : FirstIso x z where
  h0 := f.h0.trans g.h0
  unary := f.unary.trans g.unary
  kcomm := by
    intro r m
    change g.unary.e (f.unary.e (r • m)) = r • g.unary.e (f.unary.e m)
    rw [f.kcomm, g.kcomm]
  binary := g.unary.push2 f.binary + g.binary
  normal := (g.unary.normal g.kcomm f.normal).add g.normal
  arity3 := by
    rw [c.d2_add, ← g.unary.push_d2, f.arity3, g.arity3, g.unary.push_sub,
      f.unary.trans_push, sub_add_sub_cancel]

theorem cancel_binary (f : FirstIso x y) : (f.trans f.symm).binary = 0 := by
  change f.unary.symm.push2 f.binary + -f.unary.symm.push2 f.binary = 0
  rw [add_neg_cancel]

theorem cancel_binary_reverse (f : FirstIso x y) : (f.symm.trans f).binary = 0 := by
  funext i j
  change f.unary.e (-(f.unary.e.symm
    (f.binary (f.h0 (f.h0.symm i)) (f.h0 (f.h0.symm j))))) + f.binary i j = 0
  rw [map_neg, f.unary.e.apply_symm_apply, f.h0.apply_symm_apply,
    f.h0.apply_symm_apply, neg_add_cancel]

end FirstIso
end Operations

/-- One minimal two-term algebra per vertex. At the endpoints these are
expressed in the chosen coefficient coordinates ι₁ and ι₂. Intermediate
vertices need no identification with a quotient of an NCCR: their scalar
ring may just be k. -/
structure FirstModels (k : Type*) [Field k] {I : Type*} (A : I → Type*)
    [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] where
  C : I → Type*
  M : I → Type*
  [comm : ∀ i, CommRing (C i)]
  [add : ∀ i, AddCommGroup (M i)]
  [scalar : ∀ i, Module k (M i)]
  [central : ∀ i, Module (C i) (M i)]
  [compat : ∀ i, SMulCommClass (C i) k (M i)]
  act : ∀ i, Actions k (C i) (A i) (M i)
  ternary : ∀ i, (act i).cycles

attribute [instance] FirstModels.comm FirstModels.add FirstModels.scalar
  FirstModels.central FirstModels.compat

namespace FirstModels

variable {k : Type*} [Field k] {I : Type*} {A : I → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] {P : I → I → Type*}
    {X Y : I} (L : FirstModels k A)

abbrev Iso (i j : I) := FirstIso (L.ternary i) (L.ternary j)

variable (edge : ∀ i j, P i j → L.Iso i j)

/-- Composition with the inverse when an arrow points backwards. -/
def fold (edge : ∀ i j, P i j → L.Iso i j) : {i j : I} → Zig P i j → L.Iso i j
  | _, _, .nil _ => FirstIso.refl _
  | _, _, .fwd p a => (fold edge p).trans (edge _ _ a)
  | _, _, .bwd p a => (fold edge p).trans (edge _ _ a).symm

theorem fold_comm (readP : Read k A P)
    (comm : ∀ i j a, (edge i j a).h0 = readP i j a)
    (p : Zig P X Y) :
    (L.fold edge p).h0 = p.h0 readP := by
  induction p with
  | nil => rw [fold, Zig.h0]; rfl
  | fwd p a ih =>
    rw [fold, Zig.h0]
    change ((L.fold edge p).h0.trans (edge _ _ a).h0) = _
    rw [ih, comm]
  | bwd p a ih =>
    rw [fold, Zig.h0]
    change ((L.fold edge p).h0.trans (edge _ _ a).h0.symm) = _
    rw [ih, comm]

/-- The external first-stage representation need only be compared to
the arity presentation once, not on arbitrary composites. -/
theorem collapse_comm {First : Type*}
    (readP : Read k A P)
    (comm : ∀ i j a, (edge i j a).h0 = readP i j a)
    (firstH0 : First → A X ≃ₐ[k] A Y)
    (coordinates : First ≃ L.Iso X Y)
    (compatible : ∀ f, (coordinates f).h0 = firstH0 f)
    (p : Zig P X Y) :
    firstH0 (coordinates.symm (L.fold edge p)) = p.h0 readP := by
  rw [← compatible, coordinates.apply_symm_apply, L.fold_comm edge readP comm]

end FirstModels

#print axioms two_term_degrees
#print axioms FirstIso.symm
#print axioms FirstIso.trans
#print axioms FirstIso.cancel_binary
#print axioms FirstIso.cancel_binary_reverse
#print axioms FirstModels.fold_comm
#print axioms FirstModels.collapse_comm

end HigherReconstruction.FixedPhi
