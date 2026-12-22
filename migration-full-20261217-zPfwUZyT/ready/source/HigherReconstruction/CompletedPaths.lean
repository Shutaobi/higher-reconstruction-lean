import HigherReconstruction.CompletedQuotient
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Arrow replacements and the completed deletion projection

Section 6, `lem:completed-deletion`. A full word is specified either by a
composable path avoiding e, or by a composable path visiting e with h
multiplicity at each such visit. A formal sum is a function on all words.
For the original-arrow differential the input is a row expansion in actual
path rewrites, not the conclusion that the kernel is preserved or acyclic.
-/

namespace HigherReconstruction.CompletedQuotient

universe u v w

/-- Graded quiver; `deg` is minus cohomological degree. -/
structure GradedQuiver (V : Type v) (A : Type w) where
  src : A → V
  dst : A → V
  deg : A → ℕ

namespace GradedQuiver

variable {V : Type v} {A : Type w} (q : GradedQuiver V A)

def Composable : V → List A → Prop
  | _, [] => True
  | v, a :: t => q.src a = v ∧ Composable (q.dst a) t

structure Path where
  start : V
  arrows : List A
  valid : q.Composable start arrows

def Visits (e : V) (p : q.Path) : Prop :=
  p.start = e ∨ ∃ a ∈ p.arrows, q.dst a = e

/-- An actual rewrite `left ++ [a] ++ right` ↝
`left ++ (middle ++ [b]) ++ right` by one homogeneous term of d(a).
Composability of p and p' is part of their type. The replacement has
the same endpoints, and minimality means the part before b is nonempty. -/
structure Rewrite (p p' : q.Path) where
  left : List A
  right : List A
  a : A
  middle : List A
  b : A
  start : p'.start = p.start
  before : p.arrows = left ++ [a] ++ right
  after : p'.arrows = left ++ (middle ++ [b]) ++ right
  ending : q.dst b = q.dst a
  beginning : ∃ c cs, middle = c :: cs ∧ q.src c = q.src a
  ddeg : q.deg a = ((middle ++ [b]).map q.deg).sum + 1

private theorem sumAppend (xs ys : List ℕ) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

namespace Rewrite

variable {q} {p p' : q.Path} (r : q.Rewrite p p')
include r

theorem longer : p.arrows.length < p'.arrows.length := by
  obtain ⟨c,cs,he,_⟩ := r.beginning
  rw [r.before, r.after, he]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem degree : (p.arrows.map q.deg).sum = (p'.arrows.map q.deg).sum + 1 := by
  rw [r.before, r.after]
  have he := r.ddeg
  simp only [List.map_append, sumAppend, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at he ⊢
  omega

theorem visits {e : V} (h : q.Visits e p) : q.Visits e p' := by
  rcases h with h | ⟨a,ha,hend⟩
  · exact Or.inl (r.start.trans h)
  right
  rw [r.before] at ha
  rw [r.after]
  simp only [List.mem_append, List.mem_singleton] at ha ⊢
  rcases ha with (h | h) | h
  · exact ⟨a, Or.inl (Or.inl h), hend⟩
  · subst a
    exact ⟨r.b, Or.inl (Or.inr (Or.inr rfl)), r.ending.trans hend⟩
  · exact ⟨a, Or.inr h, hend⟩

end Rewrite

variable [DecidableEq V] (e : V)

/-- Record all visits, including at an initial or terminal vertex, and the
segment degrees before each visit. The last entry is the degree after the
last visit; n is the degree already traversed since the previous visit. -/
def scan : V → List A → ℕ → List ℕ × ℕ
  | v, [], n => if v = e then ([n],0) else ([],n)
  | v, a :: as, n =>
    if v = e then
      let z := scan (q.dst a) as (q.deg a)
      (n :: z.1, z.2)
    else scan (q.dst a) as (n + q.deg a)

theorem scan_sum (v : V) (ar : List A) (n : ℕ) :
    (q.scan e v ar n).1.sum + (q.scan e v ar n).2 = n + (ar.map q.deg).sum := by
  induction ar generalizing n v with
  | nil => by_cases h : v = e <;> simp [scan, h]
  | cons a as ih =>
    by_cases h : v = e
    · simp only [scan, h, if_true, List.sum_cons, List.map_cons]
      have h' := ih (q.dst a) (q.deg a)
      omega
    · simp only [scan, h, if_false, List.sum_cons, List.map_cons]
      have h' := ih (q.dst a) (n + q.deg a)
      omega

theorem scan_visits (v : V) (ar : List A) (n : ℕ) :
    (q.scan e v ar n).1 ≠ [] ↔ v = e ∨ ∃ a ∈ ar, q.dst a = e := by
  induction ar generalizing n v with
  | nil => by_cases h : v = e <;> simp [scan, h]
  | cons a as ih =>
    by_cases h : v = e
    · simp [scan, h]
    · rw [scan, if_neg h, ih]
      simp [h]

abbrev Hit := {p : q.Path // q.Visits e p}
abbrev Miss := {p : q.Path // ¬q.Visits e p}

def marked (p : q.Hit e) := q.scan e p.val.start p.val.arrows 0

def deleted : Skeletons (q.Hit e) where
  pre p := (q.marked e p).1.headD 0
  rest p := (q.marked e p).1.tail
  finalDeg p := (q.marked e p).2
  len p := p.val.arrows.length

theorem marked_cons (p : q.Hit e) :
    (q.deleted e).pre p :: (q.deleted e).rest p = (q.marked e p).1 := by
  have h : (q.marked e p).1 ≠ [] :=
    (q.scan_visits e p.val.start p.val.arrows 0).mpr p.property
  change (q.marked e p).1.headD 0 :: (q.marked e p).1.tail = _
  cases he : (q.marked e p).1 with
  | nil => exact (h he).elim
  | cons => rfl

theorem erased_degree (p : q.Hit e) :
    (q.deleted e).origDeg p = (p.val.arrows.map q.deg).sum := by
  unfold Skeletons.origDeg
  rw [← List.sum_cons, q.marked_cons]
  exact (q.scan_sum e p.val.start p.val.arrows 0).trans (Nat.zero_add _)

abbrev Word := (q.deleted e).Word ⊕ q.Miss e

def erase : q.Word e → q.Path
  | .inl w => w.1.val
  | .inr p => p.val

def hnum : q.Word e → ℕ
  | .inl w => countH ((q.deleted e).pre w.1 :: (q.deleted e).rest w.1) w.2
  | .inr _ => 0

def degWord : q.Word e → ℕ
  | .inl w => (q.deleted e).degree w
  | .inr p => (p.val.arrows.map q.deg).sum

def lenWord (w : q.Word e) : ℕ := (q.erase e w).arrows.length

theorem degWord_eq (w : q.Word e) :
    q.degWord e w = ((q.erase e w).arrows.map q.deg).sum + q.hnum e w := by
  cases w with
  | inl w => simp only [degWord, Skeletons.degree, q.erased_degree, erase, hnum]
  | inr p => simp [degWord, erase, hnum]

/-- A summand in an output coefficient of δ. The scalar includes the
Leibniz sign. At this level only the count of h's is needed, not their
positions relative to other h's. -/
structure Term (R : Type u) (out : q.Word e) where
  input : q.Word e
  scalar : R
  rewrite : q.Rewrite (q.erase e input) (q.erase e out)
  sameH : q.hnum e input = q.hnum e out

/-- Rows, not columns, have finite support. Thus one arrow may have an
infinite differential, as needed for a completed tensor algebra. -/
abbrev Rows (R : Type u) := ∀ out : q.Word e, List (q.Term e R out)

variable {R : Type u} [CommRing R]

omit [CommRing R] in
theorem Term.degree {q : GradedQuiver V A} {e : V} {out : q.Word e}
    (t : q.Term e R out) : q.degWord e t.input = q.degWord e out + 1 := by
  rw [q.degWord_eq e t.input, q.degWord_eq e out, t.sameH, t.rewrite.degree]
  omega

/-- Evaluate a row by summing all the indicated terms. -/
def evalRow {out : q.Word e} (x : q.Word e → R) : List (q.Term e R out) → R
  | [] => 0
  | t :: ts => t.scalar * x t.input + evalRow x ts

def arrowD (rs : q.Rows e R) : Module.End R (q.Word e → R) where
  toFun x out := q.evalRow e x (rs out)
  map_add' x y := by
    funext out
    change q.evalRow e (x+y) (rs out) = q.evalRow e x (rs out) + q.evalRow e y (rs out)
    induction rs out with
    | nil => simp [evalRow]
    | cons t ts ih =>
      rw [evalRow, evalRow, evalRow, Pi.add_apply, mul_add, ih, add_add_add_comm]
  map_smul' c x := by
    funext out
    change q.evalRow e (c • x) (rs out) = c * q.evalRow e x (rs out)
    induction rs out with
    | nil => simp [evalRow]
    | cons t ts ih =>
      rw [evalRow, evalRow, Pi.smul_apply, smul_eq_mul, ih, mul_add, mul_left_comm]

/-- Congruence on the actual contributing input paths suffices. -/
theorem arrowD_congr (rs : q.Rows e R) (x y : q.Word e → R) (out : q.Word e)
    (h : ∀ t : q.Term e R out, x t.input = y t.input) :
    q.arrowD e rs x out = q.arrowD e rs y out := by
  change q.evalRow e x (rs out) = q.evalRow e y (rs out)
  induction rs out with
  | nil => rfl
  | cons t ts ih => rw [evalRow, evalRow, h t, ih]

theorem arrowD_raises (rs : q.Rows e R) : Raises (q.lenWord e) (q.arrowD e rs) := by
  intro n x y h out ho
  apply q.arrowD_congr
  intro t
  have hl : q.lenWord e t.input < q.lenWord e out := t.rewrite.longer
  exact h t.input (by omega)

theorem arrowD_local (rs : q.Rows e R) : LocalD (q.degWord e) (q.arrowD e rs) := by
  intro x out h
  exact (q.arrowD_congr e rs x 0 out fun t => h _ t.degree).trans
    (congrFun (map_zero (q.arrowD e rs)) out)

/-- For an output avoiding e every contributing input avoids e, since
a homogeneous replacement cannot erase an endpoint. -/
theorem avoids_congr (rs : q.Rows e R) (x y : q.Word e → R)
    (h : ∀ p : q.Miss e, x (.inr p) = y (.inr p)) (p : q.Miss e) :
    q.arrowD e rs x (.inr p) = q.arrowD e rs y (.inr p) := by
  apply q.arrowD_congr
  intro t
  have avoid : ¬q.Visits e (q.erase e t.input) := fun hv => p.property (t.rewrite.visits hv)
  cases hw : t.input with
  | inl w => rw [hw] at avoid; exact (avoid w.1.property).elim
  | inr p' => exact h p'

/-- Restrict to words in the kernel. -/
def cut : (q.Word e → R) →ₗ[R] (q.deleted e).Series R where
  toFun x w := x (.inl w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend by zero off the kernel. -/
def incl : (q.deleted e).Series R →ₗ[R] (q.Word e → R) where
  toFun x := Sum.elim x 0
  map_add' x y := by funext w; cases w <;> simp
  map_smul' c x := by funext w; cases w <;> simp

/-- Projection to paths avoiding e. -/
def project : (q.Word e → R) →ₗ[R] (q.Miss e → R) where
  toFun x p := x (.inr p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tautological vector-space lift (not claimed to commute with d). -/
def lift : (q.Miss e → R) →ₗ[R] (q.Word e → R) where
  toFun x := Sum.elim 0 x
  map_add' x y := by funext w; cases w <;> simp
  map_smul' c x := by funext w; cases w <;> simp

@[simp] theorem cut_incl (x : (q.deleted e).Series R) : q.cut e (q.incl e x) = x := rfl
@[simp] theorem project_incl (x : (q.deleted e).Series R) :
    q.project e (q.incl e x) = 0 := rfl
@[simp] theorem project_lift (y : q.Miss e → R) : q.project e (q.lift e y) = y := rfl
@[simp] theorem cut_lift (y : q.Miss e → R) : q.cut e (q.lift e y) = 0 := rfl

theorem incl_cut {x : q.Word e → R} (h : q.project e x = 0) :
    q.incl e (q.cut e x) = x := by
  funext w
  cases w with
  | inl w => rfl
  | inr p => exact (congrFun h p).symm

theorem split (x : q.Word e → R) :
    q.incl e (q.cut e x) + q.lift e (q.project e x) = x := by
  funext w
  cases w with
  | inl w => exact add_zero _
  | inr p => exact zero_add _

def kernelδ (rs : q.Rows e R) : Module.End R ((q.deleted e).Series R) :=
  (q.cut e).comp ((q.arrowD e rs).comp (q.incl e))

theorem kernelδ_raises (rs : q.Rows e R) :
    Raises (q.deleted e).weight (q.kernelδ e rs) := by
  intro n x y h w hw
  have ha : Agree (q.lenWord e) n (q.incl e x) (q.incl e y) := by
    intro u hu
    cases u with
    | inl u => exact h u hu
    | inr p => rfl
  exact q.arrowD_raises e rs n _ _ ha (.inl w) hw

theorem kernelδ_local (rs : q.Rows e R) :
    LocalD (q.deleted e).degree (q.kernelδ e rs) := by
  intro x w h
  apply q.arrowD_local e rs (q.incl e x) (.inl w)
  intro u hu
  cases u with
  | inl u => exact h u hu
  | inr p => rfl

/-- Full differential: coefficientwise h deletions plus original-arrow
rewrites. On surviving paths only the projected arrow rewrites remain. -/
def D (rs : q.Rows e R) : Module.End R (q.Word e → R) :=
  (q.incl e).comp ((q.deleted e).D₀.comp (q.cut e)) + q.arrowD e rs

def D' (rs : q.Rows e R) : Module.End R (q.Miss e → R) :=
  (q.project e).comp ((q.arrowD e rs).comp (q.lift e))

def degMiss (p : q.Miss e) : ℕ := (p.val.arrows.map q.deg).sum

theorem D_local (rs : q.Rows e R) : LocalD (q.degWord e) (q.D e rs) := by
  intro x w h
  change q.incl e ((q.deleted e).D₀ (q.cut e x)) w + q.arrowD e rs x w = 0
  rw [q.arrowD_local e rs x w h, add_zero]
  cases w with
  | inl w => exact (q.deleted e).D₀_local (q.cut e x) w fun u hu => h (.inl u) hu
  | inr p => rfl

theorem D'_local (rs : q.Rows e R) : LocalD (q.degMiss e) (q.D' e rs) := by
  intro y p h
  apply q.arrowD_local e rs (q.lift e y) (.inr p)
  intro u hu
  cases u with
  | inl w => rfl
  | inr p' => exact h p' hu

theorem project_D (rs : q.Rows e R) (x : q.Word e → R) :
    q.project e (q.D e rs x) = q.D' e rs (q.project e x) := by
  change q.project e (q.incl e ((q.deleted e).D₀ (q.cut e x)) + q.arrowD e rs x) = _
  rw [map_add, q.project_incl, zero_add]
  funext p
  exact q.avoids_congr e rs x (q.lift e (q.project e x)) (fun _ => rfl) p

theorem D_incl (rs : q.Rows e R) (x : (q.deleted e).Series R) :
    q.D e rs (q.incl e x) =
      q.incl e ((q.deleted e).totalD (q.kernelδ e rs) x) := by
  have hp : q.project e (q.D e rs (q.incl e x)) = 0 := by
    rw [q.project_D, q.project_incl, map_zero]
  have h : q.cut e (q.D e rs (q.incl e x)) =
      (q.deleted e).totalD (q.kernelδ e rs) x := rfl
  exact (q.incl_cut e hp).symm.trans (congrArg (q.incl e) h)

variable (rs : q.Rows e R)

/-- The dg hypothesis. No acyclicity, filtration or contraction datum is
included in this hypothesis. -/
def Square : Prop := ∀ x, q.D e rs (q.D e rs x) = 0

theorem kernel_sq (dg : q.Square e rs) :
    ∀ x, (q.deleted e).totalD (q.kernelδ e rs)
       ((q.deleted e).totalD (q.kernelδ e rs) x) = 0 := by
  intro x
  have h := dg (q.incl e x)
  rw [q.D_incl, q.D_incl] at h
  exact congrArg (q.cut e) h

theorem survivor_sq (dg : q.Square e rs) (y : q.Miss e → R) :
    q.D' e rs (q.D' e rs y) = 0 := by
  have h := congrArg (q.project e) (dg (q.lift e y))
  rw [q.project_D, q.project_D, q.project_lift, map_zero] at h
  exact h

/-- Extend the corrected homotopy of the kernel by zero on the chosen
vector-space lift. -/
def homotopy : Module.End R (q.Word e → R) :=
  (q.incl e).comp (((q.deleted e).H (q.kernelδ e rs)
    (q.kernelδ_raises e rs)).comp (q.cut e))

theorem homotopy_lift (y : q.Miss e → R) :
    q.homotopy e rs (q.lift e y) = 0 := by
  simp only [homotopy, LinearMap.comp_apply, q.cut_lift, map_zero]

theorem project_homotopy (x : q.Word e → R) :
    q.project e (q.homotopy e rs x) = 0 := rfl

theorem homotopy_pure {n : ℕ} {x : q.Word e → R} (h : Pure (q.degWord e) n x) :
    Pure (q.degWord e) (n+1) (q.homotopy e rs x) := by
  have hk : Pure (q.deleted e).degree n (q.cut e x) := fun u hu => h (.inl u) hu
  intro w hw
  cases w with
  | inl u =>
    exact (q.deleted e).H_pure (q.kernelδ e rs) (q.kernelδ_raises e rs)
      (q.kernelδ_local e rs) hk u hw
  | inr p => rfl

theorem lift_pure {n : ℕ} {y : q.Miss e → R} (h : Pure (q.degMiss e) n y) :
    Pure (q.degWord e) n (q.lift e y) := by
  intro w hw
  cases w with
  | inl u => rfl
  | inr p => exact h p hw

theorem project_pure {n : ℕ} {x : q.Word e → R} (h : Pure (q.degWord e) n x) :
    Pure (q.degMiss e) n (q.project e x) := fun p hp => h (.inr p) hp

theorem contract_kernel (dg : q.Square e rs)
    {x : q.Word e → R} (hx : q.project e x = 0) :
    q.D e rs (q.homotopy e rs x) + q.homotopy e rs (q.D e rs x) = x := by
  obtain ⟨z, rfl⟩ : ∃ z, q.incl e z = x := ⟨_, q.incl_cut e hx⟩
  simp only [homotopy, LinearMap.comp_apply, q.cut_incl, q.D_incl, ← map_add]
  exact congrArg (q.incl e) ((q.deleted e).contract _ (q.kernelδ_raises e rs)
    (q.kernel_sq e rs dg) z)

/-- A linear section corrected to a chain map, i = lift − H d lift. -/
def sectionMap : (q.Miss e → R) →ₗ[R] (q.Word e → R) :=
  q.lift e - (q.homotopy e rs).comp ((q.D e rs).comp (q.lift e))

theorem sectionMap_apply (y : q.Miss e → R) :
    q.sectionMap e rs y = q.lift e y - q.homotopy e rs (q.D e rs (q.lift e y)) := rfl

theorem project_section (y : q.Miss e → R) :
    q.project e (q.sectionMap e rs y) = y := by
  rw [q.sectionMap_apply, map_sub, q.project_lift, q.project_homotopy, sub_zero]

theorem section_pure {n : ℕ} {y : q.Miss e → R} (h : Pure (q.degMiss e) n y) :
    Pure (q.degWord e) n (q.sectionMap e rs y) := by
  have hl := q.lift_pure e h
  rw [q.sectionMap_apply]
  cases n with
  | zero =>
    rw [LocalD.ground _ (q.D_local e rs) hl, map_zero, sub_zero]
    exact hl
  | succ n =>
    have hh := q.homotopy_pure e rs (LocalD.pure _ (q.D_local e rs) hl)
    intro w hw
    rw [Pi.sub_apply, hl w hw, hh w hw, sub_zero]

theorem retract (dg : q.Square e rs) (x : q.Word e → R) :
    q.D e rs (q.homotopy e rs x) + q.homotopy e rs (q.D e rs x) +
      q.sectionMap e rs (q.project e x) = x := by
  have hk : q.project e (x - q.lift e (q.project e x)) = 0 := by
    rw [map_sub, q.project_lift, sub_self]
  have h := q.contract_kernel e rs dg hk
  rw [map_sub, q.homotopy_lift, sub_zero, map_sub (q.D e rs), map_sub] at h
  rw [q.sectionMap_apply]
  exact calc
    _ = q.D e rs (q.homotopy e rs x) +
        (q.homotopy e rs (q.D e rs x) -
          q.homotopy e rs (q.D e rs (q.lift e (q.project e x)))) +
        q.lift e (q.project e x) := by abel
    _ = x := by rw [h, sub_add_cancel]

theorem section_D (dg : q.Square e rs) (y : q.Miss e → R) :
    q.D e rs (q.sectionMap e rs y) = q.sectionMap e rs (q.D' e rs y) := by
  have h := q.retract e rs dg (q.D e rs (q.lift e y))
  rw [dg, map_zero, add_zero, q.project_D, q.project_lift] at h
  rw [q.sectionMap_apply e rs y, map_sub]
  exact sub_eq_of_eq_add' h.symm

end GradedQuiver

section Homology

variable {R : Type u} [CommRing R] {B : Type v}

def cycles (deg : B → ℕ) (d : Module.End R (B → R)) (n : ℕ) : Submodule R (B → R) where
  carrier := {x | Pure deg n x ∧ d x = 0}
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero],
      by rw [map_add, hx', hy', add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨fun i hi => by rw [Pi.smul_apply, hx i hi, smul_zero],
      by rw [map_smul, hx', smul_zero]⟩

def boundaries (deg : B → ℕ) (d : Module.End R (B → R)) (n : ℕ) :
    Submodule R (cycles deg d n) where
  carrier := {z | ∃ x, Pure deg (n+1) x ∧ d x = z.val}
  zero_mem' := ⟨0, fun _ _ => rfl, map_zero d⟩
  add_mem' := by
    rintro z w ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨x+y, fun i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero],
      by rw [map_add, hx', hy']; rfl⟩
  smul_mem' := by
    rintro c z ⟨x,hx,hx'⟩
    exact ⟨c • x, fun i hi => by rw [Pi.smul_apply, hx i hi, smul_zero],
      by rw [map_smul, hx']; rfl⟩

/-- The degree −n cycles modulo boundaries of degree −(n+1) elements. -/
abbrev Cohomology (deg : B → ℕ) (d : Module.End R (B → R)) (n : ℕ) :=
  cycles deg d n ⧸ boundaries deg d n

end Homology

namespace GradedQuiver

variable {V : Type v} {A : Type w} (q : GradedQuiver V A) [DecidableEq V] (e : V)
variable {R : Type u} [CommRing R] (rs : q.Rows e R) (n : ℕ)

abbrev sourceCycles := cycles (q.degWord e) (q.D e rs) n
abbrev targetCycles := cycles (q.degMiss e) (q.D' e rs) n
abbrev sourceH := Cohomology (q.degWord e) (q.D e rs) n
abbrev targetH := Cohomology (q.degMiss e) (q.D' e rs) n

def projCycles : q.sourceCycles e rs n →ₗ[R] q.targetCycles e rs n where
  toFun x := ⟨q.project e x.val, q.project_pure e x.property.1, by
      rw [← q.project_D, x.property.2, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def secCycles (dg : q.Square e rs) : q.targetCycles e rs n →ₗ[R] q.sourceCycles e rs n where
  toFun x := ⟨q.sectionMap e rs x.val, q.section_pure e rs x.property.1, by
      rw [q.section_D e rs dg, x.property.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (q.sectionMap e rs) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (q.sectionMap e rs) c x.val)

def projH : q.sourceH e rs n →ₗ[R] q.targetH e rs n :=
  (boundaries (q.degWord e) (q.D e rs) n).mapQ
    (boundaries (q.degMiss e) (q.D' e rs) n) (q.projCycles e rs n) (by
      rintro x ⟨z,hz,hz'⟩
      exact ⟨_, q.project_pure e hz, by rw [← q.project_D, hz']; rfl⟩)

def secH (dg : q.Square e rs) : q.targetH e rs n →ₗ[R] q.sourceH e rs n :=
  (boundaries (q.degMiss e) (q.D' e rs) n).mapQ
    (boundaries (q.degWord e) (q.D e rs) n) (q.secCycles e rs n dg) (by
      rintro x ⟨z,hz,hz'⟩
      exact ⟨_, q.section_pure e rs hz, by rw [q.section_D e rs dg, hz']; rfl⟩)

theorem projH_secH (dg : q.Square e rs) (x : q.targetH e rs n) :
    q.projH e rs n (q.secH e rs n dg x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    rw [secH, Submodule.mapQ_apply, projH, Submodule.mapQ_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (q.project_section e rs z.val))

theorem secH_projH (dg : q.Square e rs) (x : q.sourceH e rs n) :
    q.secH e rs n dg (q.projH e rs n x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    rw [projH, Submodule.mapQ_apply, secH, Submodule.mapQ_apply]
    symm
    rw [Submodule.Quotient.eq]
    refine ⟨_, q.homotopy_pure e rs z.property.1, ?_⟩
    have h := q.retract e rs dg z.val
    rw [z.property.2, map_zero, add_zero] at h
    exact eq_sub_of_add_eq h

/-- In these completed path coordinates, the actual projection induces a
linear isomorphism on every degree of cohomology. We only ask that the
given arrow expansion and h differential make a square-zero differential. -/
def deletion (dg : q.Square e rs) : q.sourceH e rs n ≃ₗ[R] q.targetH e rs n where
  toLinearMap := q.projH e rs n
  invFun := q.secH e rs n dg
  left_inv := q.secH_projH e rs n dg
  right_inv := q.projH_secH e rs n dg

#print axioms scan_visits
#print axioms Rewrite.visits
#print axioms kernelδ_raises
#print axioms project_D
#print axioms retract
#print axioms deletion

end GradedQuiver
end HigherReconstruction.CompletedQuotient
