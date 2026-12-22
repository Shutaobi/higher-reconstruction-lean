import HigherReconstruction.CompletedGinzburg
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod

/-!
# Multiplication in the completed path coordinates of §6

Paths record their initial vertex, including empty paths. A coefficient
array is zero on noncomposable words. Convolution for a fixed output
word sums over its finitely many cuts, accounting for the starting
vertex of each suffix. No multiplication on the completion is assumed.
-/

namespace HigherReconstruction.CompletedPathProduct

universe u v w

open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)

section Cuts

variable {A : Type w} {R : Type u} [AddMonoid R]

def sumCuts (f : List A → List A → R) : List A → R
  | [] => f [] []
  | a :: as => f [] (a :: as) + sumCuts (fun l r => f (a :: l) r) as

/-- The identities for cut sums only use decompositions of the given
output word. -/
theorem sumCuts_congr {f g : List A → List A → R} (s : List A)
    (h : ∀ l r, l ++ r = s → f l r = g l r) : sumCuts f s = sumCuts g s := by
  induction s generalizing f g with
  | nil => exact h [] [] rfl
  | cons a as ih =>
    rw [sumCuts,sumCuts,h [] _ rfl]
    exact congrArg (_ + ·) (ih fun l r e => h (a::l) r (by simp [e]))

theorem sumCuts_zero (s : List A) : sumCuts (R:=R) (fun _ _ => 0) s = 0 := by
  induction s with
  | nil => rfl
  | cons a as ih => simp only [sumCuts,ih,zero_add]

theorem sumCuts_only_first (f : List A → List A → R) (s : List A)
    (h : ∀ l r, l ≠ [] → f l r = 0) : sumCuts f s = f [] s := by
  cases s with
  | nil => rfl
  | cons a as =>
    rw [sumCuts, sumCuts_congr (g:=fun _ _ => 0) as (fun l r _ => h (a::l) r (by simp)),
      sumCuts_zero,add_zero]

theorem sumCuts_only_last (f : List A → List A → R) (s : List A)
    (h : ∀ l r, r ≠ [] → f l r = 0) : sumCuts f s = f s [] := by
  induction s generalizing f with
  | nil => rfl
  | cons a as ih =>
    rw [sumCuts,h [] _ (by simp),zero_add]
    exact ih _ (fun l r he => h (a::l) r he)

end Cuts

section Triple

variable {A : Type w} {R : Type u} [AddCommMonoid R]

theorem sumCuts_add (f g : List A → List A → R) (s : List A) :
    sumCuts (fun l r => f l r + g l r) s = sumCuts f s + sumCuts g s := by
  induction s generalizing f g with
  | nil => rfl
  | cons a as ih =>
    simp only [sumCuts, ih]
    ac_rfl

/-- Reindex all ternary factorizations of a fixed output word. -/
theorem sumCuts_triple (f : List A → List A → List A → R) (s : List A) :
    sumCuts (fun l r => sumCuts (fun a b => f a b r) l) s =
      sumCuts (fun l r => sumCuts (fun b c => f l b c) r) s := by
  induction s generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [sumCuts]
    rw [sumCuts_add, ← add_assoc, ih]

end Triple

section Scale

variable {A : Type w} {R : Type u} [Semiring R]

theorem sumCuts_mul_left (c : R) (f : List A → List A → R) (s : List A) :
    sumCuts (fun l r => c * f l r) s = c * sumCuts f s := by
  induction s generalizing f with
  | nil => rfl
  | cons a as ih => simp only [sumCuts, ih, mul_add]

theorem sumCuts_mul_right (c : R) (f : List A → List A → R) (s : List A) :
    sumCuts (fun l r => f l r * c) s = sumCuts f s * c := by
  induction s generalizing f with
  | nil => rfl
  | cons a as ih => simp only [sumCuts, ih, add_mul]

end Scale

variable {V : Type v} {A : Type w} (q : GradedQuiver V A)
variable {R : Type u} [CommRing R]

abbrev Arr (R : Type u) (V : Type v) (A : Type w) := V → List A → R

/-- The full coefficient product, with all non-paths set to zero. -/
def coeffs (R : Type u) [CommRing R] : Submodule R (Arr R V A) where
  carrier := {x | ∀ v s, ¬q.Composable v s → x v s = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy v s hs
    exact (congrArg₂ (·+·) (hx v s hs) (hy v s hs)).trans (add_zero _)
  smul_mem' := fun c x hx v s hs => by
    change c * x v s = _
    rw [hx v s hs,mul_zero]

def mul (x y : Arr R V A) : Arr R V A := fun v s =>
  sumCuts (fun l r => x v l * y (finish q v l) r) s

/-- Multiplication already preserves composability before completion is
identified with any tensor product. -/
theorem mul_valid {x y : Arr R V A} (hx : x ∈ coeffs q R) (hy : y ∈ coeffs q R) :
    mul q x y ∈ coeffs q R := by
  intro v s hs
  change sumCuts _ s = 0
  rw [sumCuts_congr (g:=fun _ _ => 0) s, sumCuts_zero]
  intro l r hl
  by_cases h : q.Composable v l
  · have he : ¬q.Composable (finish q v l) r := fun hr =>
      hs (hl ▸ (composable_append q v l r).mpr ⟨h,hr⟩)
    exact (congrArg (_ * ·) (hy _ _ he)).trans (mul_zero _)
  · exact (congrArg (· * _) (hx _ _ h)).trans (zero_mul _)

theorem mul_assoc (x y z : Arr R V A) : mul q (mul q x y) z = mul q x (mul q y z) := by
  funext v s
  change sumCuts (fun l r => sumCuts _ l * z (finish q v l) r) s =
    sumCuts (fun l r => x v l * sumCuts _ r) s
  trans sumCuts (fun l r => sumCuts
    (fun a b => x v a * y (finish q v a) b * z (finish q (finish q v a) b) r) l) s
  · apply sumCuts_congr
    intro l r _
    rw [← sumCuts_mul_right]
    apply sumCuts_congr
    intro a b hab
    rw [← finish_append,hab]
  · rw [sumCuts_triple]
    apply sumCuts_congr
    intro l r _
    rw [← sumCuts_mul_left]
    apply sumCuts_congr
    intro b c _
    exact _root_.mul_assoc _ _ _

/-- One trivial path at each vertex. This makes sense even before
finiteness of the vertex set is used. -/
def unit : Arr R V A := fun _ s => if s.isEmpty then 1 else 0

theorem unit_valid : (unit : Arr R V A) ∈ coeffs q R := by
  intro v s hs
  cases s with
  | nil => exact (hs trivial).elim
  | cons => rfl

theorem unit_mul (x : Arr R V A) : mul q unit x = x := by
  funext v s
  change sumCuts (fun l r => (unit : Arr R V A) v l * x (finish q v l) r) s = _
  rw [sumCuts_only_first]
  · exact one_mul _
  · intro l r h
    cases l with
    | nil => exact (h rfl).elim
    | cons => exact zero_mul _

theorem mul_unit (x : Arr R V A) : mul q x unit = x := by
  funext v s
  change sumCuts (fun l r => x v l * (unit : Arr R V A) (finish q v l) r) s = _
  rw [sumCuts_only_last]
  · exact mul_one _
  · intro l r h
    cases r with
    | nil => exact (h rfl).elim
    | cons => exact mul_zero _

theorem add_mul (x y z : Arr R V A) : mul q (x+y) z = mul q x z + mul q y z := by
  funext v s
  simp only [mul,Pi.add_apply, _root_.add_mul,sumCuts_add]

theorem mul_add (x y z : Arr R V A) : mul q x (y+z) = mul q x y + mul q x z := by
  funext v s
  simp only [mul,Pi.add_apply, _root_.mul_add,sumCuts_add]

theorem zero_mul_path : ∀ z : Arr R V A, mul q 0 z = 0 := by
  intro z
  funext v s
  simp only [mul,Pi.zero_apply,zero_mul,sumCuts_zero]

theorem mul_zero_path : ∀ z : Arr R V A, mul q z 0 = 0 := by
  intro z
  funext v s
  simp only [mul,Pi.zero_apply,mul_zero,sumCuts_zero]

/-- The ordinary graded degree of this completed basis word (opposite
of cohomological degree). Every cut splits this total additively. -/
def wordDegree (s : List A) : ℕ := (s.map q.deg).sum

theorem degree_append (l r : List A) :
    wordDegree q (l++r) = wordDegree q l + wordDegree q r := by
  induction l with
  | nil => simp [wordDegree]
  | cons a l ih =>
    change q.deg a + wordDegree q (l++r) = (q.deg a+wordDegree q l)+wordDegree q r
    omega

def Homogeneous (n : ℕ) (x : Arr R V A) : Prop :=
  ∀ v s, wordDegree q s ≠ n → x v s = 0

theorem mul_homogeneous {n m : ℕ} {x y : Arr R V A}
    (hx : Homogeneous q n x) (hy : Homogeneous q m y) :
    Homogeneous q (n+m) (mul q x y) := by
  intro v s hs
  change sumCuts _ s = 0
  rw [sumCuts_congr (g:=fun _ _ => 0) s,sumCuts_zero]
  intro l r h
  by_cases hl : wordDegree q l = n
  · have hr : wordDegree q r ≠ m := fun h' =>
      hs (by rw [← h, degree_append q,hl,h'])
    rw [hy _ _ hr,mul_zero]
  · rw [hx _ _ hl,zero_mul]

/-- The filtration of letter weights need not count all letters. -/
def weight (w : A → ℕ) (s : List A) : ℕ := (s.map w).sum

theorem weight_append (w : A → ℕ) (l r : List A) :
    weight w (l++r) = weight w l + weight w r := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    change w a + weight w (l++r) = (w a+weight w l)+weight w r
    omega

def SameBelow (w : A → ℕ) (b : ℕ) (x y : Arr R V A) : Prop :=
  ∀ v s, weight w s < b → x v s = y v s

/-- Continuity in both factors, uniformly on an entire length jet. -/
theorem mul_below (w : A → ℕ) {b : ℕ} {x x' y y' : Arr R V A}
    (hx : SameBelow w b x x') (hy : SameBelow w b y y') :
    SameBelow w b (mul q x y) (mul q x' y') := by
  intro v s hs
  apply sumCuts_congr
  intro l r hl
  rw [← hl, weight_append] at hs
  rw [hx v l (by omega), hy (finish q v l) r (by omega)]

/-- The actual multiplicative, descending filtration by coefficient
vanishing. -/
theorem mul_raises (w : A → ℕ) {n m : ℕ} {x y : Arr R V A}
    (hx : SameBelow w n x 0) (hy : SameBelow w m y 0) :
    SameBelow w (n+m) (mul q x y) 0 := by
  intro v s hs
  change sumCuts _ s = 0
  apply (sumCuts_congr (g:=fun _ _ => 0) s ?_).trans (sumCuts_zero s)
  intro l r h
  rw [← h,weight_append] at hs
  by_cases hl : weight w l < n
  · rw [hx _ _ hl]
    exact zero_mul _
  · have hr : weight w r < m := by omega
    rw [hy _ _ hr]
    exact mul_zero _

section Mask

variable (e : V)

def Avoid (v : V) (s : List A) : Prop := v ≠ e ∧ ∀ a ∈ s, q.dst a ≠ e

theorem finish_avoids {v : V} {s : List A} (h : Avoid q e v s) : finish q v s ≠ e := by
  induction s generalizing v with
  | nil => exact h.1
  | cons a s ih =>
    exact ih ⟨h.2 a (by simp),fun b hb => h.2 b (List.mem_cons_of_mem _ hb)⟩

theorem avoid_append (v : V) (l r : List A) :
    Avoid q e v (l ++ r) ↔ Avoid q e v l ∧ Avoid q e (finish q v l) r := by
  constructor
  · intro h
    have h' : Avoid q e v l := ⟨h.1,fun a ha => h.2 a (List.mem_append.mpr (Or.inl ha))⟩
    exact ⟨h',finish_avoids q e h',fun a ha => h.2 a (List.mem_append.mpr (Or.inr ha))⟩
  · rintro ⟨h,h'⟩
    exact ⟨h.1,fun a ha => (List.mem_append.mp ha).elim (h.2 a) (h'.2 a)⟩

theorem avoids_not_visits (p : q.Path) : Avoid q e p.start p.arrows ↔ ¬q.Visits e p := by
  unfold Avoid GradedQuiver.Visits
  classical
  push_neg
  rfl

variable [DecidableEq V]

instance (v : V) (s : List A) : Decidable (Avoid q e v s) := by
  unfold Avoid
  infer_instance

def mask (x : Arr R V A) : Arr R V A :=
  fun v s => if Avoid q e v s then x v s else 0

theorem mask_valid {x : Arr R V A} (hx : x ∈ coeffs q R) : mask q e x ∈ coeffs q R := by
  intro v s h
  simp [mask,hx v s h]

theorem mask_sq (x : Arr R V A) : mask q e (mask q e x) = mask q e x := by
  funext v s
  by_cases h : Avoid q e v s <;> simp [mask,h]

/-- Deleting a vertex is multiplicative on complete coefficients.
The unit on the image retains only trivial paths at the other vertices. -/
theorem mask_mul (x y : Arr R V A) : mask q e (mul q x y) = mul q (mask q e x) (mask q e y) := by
  funext v s
  by_cases h : Avoid q e v s
  · rw [mask,if_pos h]
    apply sumCuts_congr
    intro l r hl
    have hz := (avoid_append q e v l r).mp (hl.symm ▸ h)
    simp [mask,hz.1,hz.2]
  · rw [mask,if_neg h]
    symm
    trans sumCuts (R:=R) (fun _ _ => 0) s
    · apply sumCuts_congr
      intro l r hl
      have hh : ¬(Avoid q e v l ∧ Avoid q e (finish q v l) r) := fun h' =>
        h (hl ▸ (avoid_append q e v l r).mpr h')
      by_cases h₁ : Avoid q e v l
      · have h₂ : ¬Avoid q e (finish q v l) r := fun hz => hh ⟨h₁,hz⟩
        simp [mask,h₂]
      · simp [mask,h₁]
    · exact sumCuts_zero s

theorem mask_unit_mul (x : Arr R V A) :
    mul q (mask q e unit) (mask q e x) = mask q e x :=
  (mask_mul q e unit x).symm.trans (congrArg (mask q e) (unit_mul q x))

theorem mask_mul_unit (x : Arr R V A) :
    mul q (mask q e x) (mask q e unit) = mask q e x :=
  (mask_mul q e x unit).symm.trans (congrArg (mask q e) (mul_unit q x))

theorem mask_continuous (w : A → ℕ) {b : ℕ} {x y : Arr R V A} (h : SameBelow w b x y) :
    SameBelow w b (mask q e x) (mask q e y) := by
  intro v s hs
  simp [mask,h v s hs]

end Mask

section Complete

variable (w : A → ℕ)

/-- Keep coefficients of weight < n. Truncation has no summability
hypothesis, because each coefficient is defined individually. -/
def trunc (n : ℕ) (x : Arr R V A) : Arr R V A :=
  fun v s => if weight w s < n then x v s else 0

theorem trunc_valid (n : ℕ) {x : Arr R V A} (hx : x ∈ coeffs q R) :
    trunc w n x ∈ coeffs q R := by
  intro v s h
  simp [trunc,hx v s h]

theorem trunc_pure (n : ℕ) {d : ℕ} {x : Arr R V A} (h : Homogeneous q d x) :
    Homogeneous q d (trunc w n x) := by
  intro v s hs
  simp [trunc,h v s hs]

theorem trunc_trunc (x : Arr R V A) {n m : ℕ} (h : n ≤ m) :
    trunc w n (trunc w m x) = trunc w n x := by
  funext v s
  by_cases hs : weight w s < n
  · simp [trunc,hs,lt_of_lt_of_le hs h]
  · simp [trunc,hs]

theorem trunc_below {n : ℕ} (x : Arr R V A) :
    SameBelow w n (trunc w n x) x := by
  intro v s hs
  simp [trunc,hs]

theorem below_iff_trunc_eq {n : ℕ} {x y : Arr R V A} :
    SameBelow w n x y ↔ trunc w n x = trunc w n y := by
  constructor
  · intro h
    funext v s
    by_cases hs : weight w s < n
    · simp [trunc,hs,h v s hs]
    · simp [trunc,hs]
  · intro h v s hs
    simpa [trunc,hs] using congrFun (congrFun h v) s

theorem trunc_mul (n : ℕ) (x y : Arr R V A) :
    trunc w n (mul q (trunc w n x) (trunc w n y)) = trunc w n (mul q x y) :=
  (below_iff_trunc_eq w).mp (mul_below q w (trunc_below w x) (trunc_below w y))

/-- A compatible system of finite jets. Here each jet is represented by
zero extension. Finite dimensionality is a separate support fact. -/
structure Jets (R V A : Type*) [CommRing R] (w : A → ℕ) where
  jet : ℕ → Arr R V A
  compatible : ∀ {n m}, n ≤ m → trunc w n (jet m) = jet n

namespace Jets

variable (j : Jets R V A w)

def limit : Arr R V A := fun v s => j.jet (weight w s+1) v s

@[simp] theorem trunc_limit (n : ℕ) : trunc w n (j.limit w) = j.jet n := by
  funext v s
  by_cases h : weight w s < n
  · have he := congrFun (congrFun (j.compatible (show weight w s+1 ≤ n by omega)) v) s
    simpa [trunc,limit,h] using he.symm
  · have he := congrFun (congrFun (j.compatible (le_refl n)) v) s
    simpa [trunc,h] using he

theorem limit_valid (h : ∀ n, j.jet n ∈ coeffs q R) :
    j.limit w ∈ coeffs q R :=
  fun v s hv => h _ v s hv

theorem limit_pure {d : ℕ} (h : ∀ n, Homogeneous q d (j.jet n)) :
    Homogeneous q d (j.limit w) :=
  fun v s hs => h _ v s hs

end Jets

theorem limit_unique {x y : Arr R V A}
    (h : ∀ n, trunc w n x = trunc w n y) : x = y := by
  funext v s
  exact (below_iff_trunc_eq w).mpr (h (weight w s+1)) v s (Nat.lt_succ_self _)

def jetsEquiv : Arr R V A ≃ Jets R V A w where
  toFun x := ⟨fun n => trunc w n x,fun h => trunc_trunc w x h⟩
  invFun j := j.limit w
  left_inv x := limit_unique w (fun n => Jets.trunc_limit w _ n)
  right_inv j := by
    have he : (fun n => trunc w n (j.limit w)) = j.jet := funext (j.trunc_limit w)
    cases j
    simp only at he ⊢
    congr

/-- Every coefficientwise compatible system of path jets has a unique
limit in the homogeneous degree. -/
theorem genuine_completion {j : Jets R V A w} {d : ℕ}
    (hv : ∀ n, j.jet n ∈ coeffs q R) (hd : ∀ n, Homogeneous q d (j.jet n)) :
    ∃! x : Arr R V A, (x ∈ coeffs q R ∧ Homogeneous q d x) ∧
      ∀ n, trunc w n x = j.jet n := by
  refine ⟨j.limit w, ⟨⟨j.limit_valid q w hv,j.limit_pure q w hd⟩, j.trunc_limit w⟩,?_⟩
  rintro x ⟨_,he⟩
  exact limit_unique w (fun n => (he n).trans (j.trunc_limit w n).symm)

end Complete

section Finite

noncomputable section

/-- All words of length strictly less than n over a finite alphabet.
Repeated letters are allowed. -/
def shortWords [Fintype A] : ℕ → Finset (List A)
  | 0 => ∅
  | n+1 => by
    classical
    exact insert [] (Finset.univ.biUnion fun a => (shortWords n).image (List.cons a))

theorem mem_shortWords [Fintype A] (s : List A) (n : ℕ) :
    s ∈ shortWords n ↔ s.length < n := by
  classical
  induction n generalizing s with
  | zero => simp [shortWords]
  | succ n ih =>
    cases s with
    | nil => simp [shortWords]
    | cons a as =>
      simp only [shortWords,Finset.mem_insert,List.cons_ne_nil, false_or,
        Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,List.cons.injEq,
        List.length_cons,Nat.add_lt_add_iff_right, ih]
      constructor
      · rintro ⟨b,l,h,hba,hle⟩
        simpa [hle] using h
      · intro h
        exact ⟨a,as,h,rfl,rfl⟩

/-- Every genuinely degreewise bounded jet lies in the finite-support
polynomial subspace. -/
theorem finite_support_of_bounded [Fintype V] [Fintype A] {x : Arr R V A}
    (n : ℕ) (hx : ∀ v s, n ≤ s.length → x v s = 0) :
    (Function.support (fun p : V × List A => x p.1 p.2)).Finite := by
  classical
  apply ((Finset.univ : Finset V).product (shortWords n)).finite_toSet.subset
  intro p hp
  have h : x p.1 p.2 ≠ 0 := hp
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_shortWords p.2 n).mpr
    (by by_contra! he; exact h (hx _ _ he))⟩

theorem length_weight (s : List A) : weight (fun _ => 1) s = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change 1 + weight (fun _ => 1) s = s.length + 1
    omega

theorem finite_trunc [Fintype V] [Fintype A] (n : ℕ) (x : Arr R V A) :
    (Function.support (fun p : V × List A => trunc (fun _ => 1) n x p.1 p.2)).Finite := by
  apply finite_support_of_bounded n
  intro v s hs
  simp [trunc,length_weight,not_lt.mpr hs]

end
end Finite

section Augmented

variable (e : V)

/-- The genuine extra loop, not a degree-zero placeholder. -/
def withH : GradedQuiver V (A ⊕ Unit) where
  src := Sum.elim q.src (fun _ => e)
  dst := Sum.elim q.dst (fun _ => e)
  deg := Sum.elim q.deg (fun _ => 1)

def origWeight : A ⊕ Unit → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
def hWeight : A ⊕ Unit → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem h_count_le (s : List (A ⊕ Unit)) :
    weight hWeight s ≤ wordDegree (withH q e) s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change hWeight a + weight hWeight s ≤ (withH q e).deg a + wordDegree (withH q e) s
    cases a with
    | inl a =>
      change 0 + weight hWeight s ≤ q.deg a + wordDegree (withH q e) s
      omega
    | inr x =>
      change 1 + weight hWeight s ≤ 1 + wordDegree (withH q e) s
      omega

theorem length_split (s : List (A ⊕ Unit)) :
    s.length = weight origWeight s + weight hWeight s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change s.length + 1 = origWeight a + weight origWeight s + (hWeight a + weight hWeight s)
    cases a with
    | inl a => change s.length + 1 = 1 + weight origWeight s + (0 + weight hWeight s); omega
    | inr x => change s.length + 1 = 0 + weight origWeight s + (1 + weight hWeight s); omega

/-- At fixed cohomological degree -d, the two topologies have cofinal
basic neighbourhoods. No uniform total-letter bound exists in all degrees. -/
theorem cofinal_graded {d n : ℕ} {x y : Arr R V (A ⊕ Unit)}
    (hx : Homogeneous (withH q e) d x) (hy : Homogeneous (withH q e) d y) :
    (SameBelow origWeight n x y → SameBelow (fun _ => 1) n x y) ∧
    (SameBelow (fun _ => 1) (n+d) x y → SameBelow origWeight n x y) := by
  constructor
  · intro h v s hs
    rw [length_weight, length_split] at hs
    exact h v s (by omega)
  · intro h v s hs
    by_cases hd : wordDegree (withH q e) s = d
    · apply h
      rw [length_weight,length_split]
      have hn := h_count_le q e s
      omega
    · rw [hx v s hd, hy v s hd]

/-- Truncating in *only original arrows* gives finite support once the
homogeneous degree is specified. This is the topology used in Lemma 6.3. -/
theorem finite_orig_trunc [Fintype V] [Fintype A] (n : ℕ)
    {d : ℕ} {x : Arr R V (A ⊕ Unit)} (h : Homogeneous (withH q e) d x) :
    (Function.support (fun p : V × List (A ⊕ Unit) => trunc origWeight n x p.1 p.2)).Finite := by
  apply finite_support_of_bounded (n+d)
  intro v s hs
  by_cases hd : wordDegree (withH q e) s = d
  · have hn := h_count_le q e s
    have hl := length_split s
    simp [trunc,not_lt.mpr (show n ≤ weight origWeight s by omega)]
  · simp [trunc,h v s hd]

end Augmented

#print axioms sumCuts_triple
#print axioms mul_valid
#print axioms mul_assoc
#print axioms unit_valid
#print axioms unit_mul
#print axioms mul_homogeneous
#print axioms mul_below
#print axioms mul_raises
#print axioms mask_mul
#print axioms mask_unit_mul
#print axioms trunc_mul
#print axioms genuine_completion
#print axioms finite_orig_trunc
#print axioms cofinal_graded

end HigherReconstruction.CompletedPathProduct
