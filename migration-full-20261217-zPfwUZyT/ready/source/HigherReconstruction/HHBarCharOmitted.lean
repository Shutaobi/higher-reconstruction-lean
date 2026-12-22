import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Basic

/-!
# §2.4: the omitted-coordinate filtration

There is no assumption on the dimension of V, or the arities of its
elements. F n is the span of all products of n operators applied to
arbitrary vectors. Anticommutation and squares zero yield a uniform
bound by the number of omitted directions.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Omitted

variable {k I V : Type*} [Field k] [AddCommGroup V] [Module k V]

variable (e : I → Module.End k V)

def act (w : List I) (v : V) : V := w.foldr (fun i y => e i y) v

theorem act_cons (i : I) (w : List I) (v : V) :
    act e (i::w) v = e i (act e w v) := rfl

theorem act_append (w u : List I) (v : V) :
    act e (w++u) v = act e w (act e u v) := by
  simp [act]

structure Exterior : Prop where
  square : ∀ i v, e i (e i v) = 0
  anti : ∀ i j v, e i (e j v) = -e j (e i v)

variable {e}

theorem Exterior.repeat_zero (E : Exterior e) {w : List I} {i : I} (h : i ∈ w) (v : V) :
    e i (act e w v) = 0 := by
  induction w with
  | nil => simp at h
  | cons j w ih =>
    rw [act_cons]
    rcases List.mem_cons.mp h with eq | h
    · subst j; exact E.square _ _
    · rw [E.anti,ih h,map_zero,neg_zero]

theorem Exterior.zero_of_not_nodup (E : Exterior e) {w : List I} (h : ¬w.Nodup) (v : V) :
    act e w v = 0 := by
  induction w with
  | nil => simp at h
  | cons i w ih =>
    rw [act_cons]
    by_cases hi : i ∈ w
    · exact E.repeat_zero hi v
    · rw [ih (fun hw => h (List.nodup_cons.mpr ⟨hi,hw⟩)),map_zero]

theorem Exterior.long_zero [Fintype I] (E : Exterior e) {w : List I}
    (h : Fintype.card I < w.length) (v : V) : act e w v = 0 :=
  E.zero_of_not_nodup (fun hw => not_lt_of_ge hw.length_le_card h) v

variable (e)

def F (n : ℕ) : Submodule k V :=
  Submodule.span k {v | ∃ w : List I, w.length = n ∧ ∃ z, act e w z = v}

theorem inside (w : List I) (v : V) : act e w v ∈ F e w.length :=
  Submodule.subset_span ⟨w,rfl,v,rfl⟩

theorem start (v : V) : v ∈ F e 0 := inside e [] v

theorem step (i : I) {v : V} {n : ℕ} (hv : v ∈ F e n) : e i v ∈ F e (n+1) := by
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w,hw,z,rfl⟩ := h
    subst n
    exact inside e (i::w) z
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem step_word (w : List I) {v : V} {n : ℕ} (hv : v ∈ F e n) :
    act e w v ∈ F e (w.length+n) := by
  induction w with
  | nil => rw [List.length_nil,zero_add]; exact hv
  | cons i w ih =>
    rw [List.length_cons,show w.length + 1 + n = w.length + n + 1 by omega]
    exact step e i ih

theorem finish [Fintype I] (E : Exterior e) {v : V} {n : ℕ}
    (h : Fintype.card I < n) (hv : v ∈ F e n) : v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,z,rfl⟩ := hx
    exact E.long_zero (by rw [hw]; exact h) _
  | zero => rfl
  | add _ _ _ _ ha hb => rw [ha,hb,zero_add]
  | smul _ _ _ hx => rw [hx,smul_zero]

variable (D : Module.End k V)

theorem comm_word (h : ∀ i v, D (e i v) = e i (D v)) (w : List I) (v : V) :
    D (act e w v) = act e w (D v) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [act_cons,h,ih,act_cons]

theorem raises {d : ℕ} (h : ∀ i v, D (e i v) = e i (D v)) (top : ∀ v, D v ∈ F e d)
    {v : V} {n : ℕ} (hv : v ∈ F e n) : D v ∈ F e (n+d) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,z,rfl⟩ := hx
    rw [comm_word e D h,← hw]; exact step_word e w (top z)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem iterate_mem {d : ℕ} (h : ∀ i v, D (e i v) = e i (D v)) (top : ∀ v, D v ∈ F e d)
    (v : V) (n : ℕ) : (⇑D)^[n] v ∈ F e (n*d) := by
  induction n with
  | zero => rw [zero_mul]; exact start e v
  | succ n ih => rw [Function.iterate_succ_apply',Nat.succ_mul]; exact raises e D h top ih

theorem nilpotent [Fintype I] (E : Exterior e) {d : ℕ}
    (h : ∀ i v, D (e i v) = e i (D v)) (top : ∀ v, D v ∈ F e d)
    (v : V) (n : ℕ) (size : Fintype.card I < n*d) : (⇑D)^[n] v = 0 :=
  finish e E size (iterate_mem e D h top v n)

#print axioms Exterior.long_zero
#print axioms nilpotent
end HigherReconstruction.Characteristic.Omitted
