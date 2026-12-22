import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Module.Submodule.Basic

/-!
## Compatible arrays with finitely visible labels

If each label is visible starting at a specified stage, a compatible array
of coefficients is the same thing as one compatible sequence per label.
Coefficients at stages before a label is visible are read by reduction.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarBirthLimit

open LinearMap

universe u v w

variable {k : Type u} [CommRing k]
variable {Y : ℕ → Type v} [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
variable (down : ∀ i, Y (i + 1) →ₗ[k] Y i)

/-- Composite of the adjacent transition maps. -/
def reduce {m n : ℕ} (h : m ≤ n) : Y n →ₗ[k] Y m :=
  Nat.leRecOn (C := fun j => Y j →ₗ[k] Y m) h
    (fun {j} f => f.comp (down j)) LinearMap.id

@[simp] theorem reduce_refl (n : ℕ) : reduce down (le_refl n) = LinearMap.id :=
  Nat.leRecOn_self _

theorem reduce_succ {m n : ℕ} (h : m ≤ n) :
    reduce down (Nat.le.step h) = (reduce down h).comp (down n) :=
  Nat.leRecOn_succ h _

@[simp] theorem reduce_adj (n : ℕ) : reduce down (Nat.le_succ n) = down n := by
  rw [reduce_succ down (le_refl n), reduce_refl, id_comp]

theorem reduce_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    reduce down (h.trans h') = (reduce down h).comp (reduce down h') := by
  induction h' with
  | refl => simp
  | @step n hn ih =>
    exact (reduce_succ down (h.trans hn)).trans
      (by rw [ih, reduce_succ down hn, LinearMap.comp_assoc])

/-- Compatible sequences of individual coefficients. -/
def sequences : Submodule k (∀ i, Y i) where
  carrier := {y | ∀ i, down i (y (i + 1)) = y i}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy i
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx i) (hy i))
  smul_mem' := by
    intro c x hx i
    exact (map_smul _ _ _).trans (congrArg (c • ·) (hx i))

theorem reduce_seq (x : sequences down) {m n : ℕ} (h : m ≤ n) :
    reduce down h (x.val n) = x.val m := by
  induction h with
  | refl => rw [reduce_refl]; rfl
  | @step n hn ih => rw [reduce_succ down hn, LinearMap.comp_apply, x.property n, ih]

variable {A : Type w} (birth : A → ℕ)

abbrev Seen (n : ℕ) := {a : A // birth a ≤ n}

def embed {m n : ℕ} (h : m ≤ n) (a : Seen birth m) : Seen birth n :=
  ⟨a.val, a.property.trans h⟩

/-- An inverse sequence with the label set growing at each stage. -/
def arrays : Submodule k (∀ i, Seen birth i → Y i) where
  carrier := {x | ∀ i a, down i (x (i + 1) (embed birth (Nat.le_succ i) a)) = x i a}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy i a
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx i a) (hy i a))
  smul_mem' := by
    intro c x hx i a
    exact (map_smul _ _ _).trans (congrArg (c • ·) (hx i a))

theorem reduce_array (x : arrays down birth) {m n : ℕ} (h : m ≤ n) (a : Seen birth m) :
    reduce down h (x.val n (embed birth h a)) = x.val m a := by
  induction h with
  | refl => rw [reduce_refl]; rfl
  | @step n hn ih =>
    rw [reduce_succ down hn, LinearMap.comp_apply]
    have h := x.property n (embed birth hn a)
    change down n (x.val (n + 1) (embed birth (Nat.le.step hn) a)) = _ at h
    rw [h, ih]

/-- Read a coefficient at the first stage at which both it and the target are visible. -/
def read (x : arrays down birth) (a : A) (i : ℕ) : Y i :=
  let n := max i (birth a)
  reduce down (le_max_left i (birth a))
    (x.val n ⟨a, le_max_right i (birth a)⟩)

theorem read_eq (x : arrays down birth) (a : A) {i n : ℕ}
    (hi : i ≤ n) (ha : birth a ≤ n) :
    read down birth x a i = reduce down hi (x.val n ⟨a, ha⟩) := by
  unfold read
  let j := max i (birth a)
  have hj : j ≤ n := max_le hi ha
  have he := reduce_array down birth x hj ⟨a, le_max_right i (birth a)⟩
  change reduce down hj (x.val n ⟨a, ha⟩) = x.val j ⟨a, le_max_right i (birth a)⟩ at he
  change reduce down (le_max_left i (birth a)) (x.val j ⟨a, le_max_right i (birth a)⟩) = _
  rw [← he, ← LinearMap.comp_apply, ← reduce_comp down (le_max_left i (birth a)) hj]

theorem read_step (x : arrays down birth) (a : A) (i : ℕ) :
    down i (read down birth x a (i + 1)) = read down birth x a i := by
  let n := max (i + 1) (birth a)
  have hn : i + 1 ≤ n := le_max_left _ _
  have ha : birth a ≤ n := le_max_right _ _
  rw [read_eq down birth x a hn ha, read_eq down birth x a ((Nat.le_succ i).trans hn) ha,
    reduce_comp down (Nat.le_succ i) hn, LinearMap.comp_apply, reduce_adj]

/-- Exchange a compatible limit of arrays with a product of compatible limits. -/
def exchange : arrays down birth ≃ₗ[k] (A → sequences down) where
  toFun x a := ⟨read down birth x a, read_step down birth x a⟩
  invFun y := ⟨fun i a => (y a.val).val i, fun i a => (y a.val).property i⟩
  left_inv x := by
    apply Subtype.ext
    funext i a
    exact (read_eq down birth x a.val (le_refl i) a.property).trans
      (by rw [reduce_refl]; rfl)
  right_inv y := by
    funext a
    apply Subtype.ext
    funext i
    exact reduce_seq down (y a) (le_max_left i (birth a))
  map_add' x y := by
    funext a
    apply Subtype.ext
    funext i
    exact map_add _ _ _
  map_smul' c x := by
    funext a
    apply Subtype.ext
    funext i
    exact map_smul _ _ _

@[simp] theorem exchange_symm_component (y : A → sequences down) (i : ℕ) (a : Seen birth i) :
    ((exchange down birth).symm y).val i a = (y a.val).val i := rfl

theorem exchange_seen (x : arrays down birth) (i : ℕ) (a : Seen birth i) :
    ((exchange down birth x) a.val).val i = x.val i a := by
  change read down birth x a.val i = x.val i a
  rw [read_eq down birth x a.val (le_refl i) a.property, reduce_refl]
  rfl

#print axioms reduce_comp
#print axioms reduce_seq
#print axioms reduce_array
#print axioms read_eq
#print axioms exchange
#print axioms exchange_seen

end HigherReconstruction.CompletedBarBirthLimit
