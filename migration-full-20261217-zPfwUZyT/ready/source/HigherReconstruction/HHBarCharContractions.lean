import HigherReconstruction.CompletedDiagonalOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The contraction filtration on actual exterior endomorphisms

The coefficient ring may already contain Laurent variables or t. The
finite bound comes from the omitted directions, not the ambient module.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Point
open HigherReconstruction.CompletedDiagonalOperators

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (e : I → Module.Dual R V)

def mono (w : List I) : Ops R V := (w.map fun i => contract (e i)).prod

theorem mono_nil : mono e [] = 1 := rfl

theorem mono_cons (i : I) (w : List I) :
    mono e (i::w) = contract (e i) * mono e w := rfl

theorem mono_append (w v : List I) : mono e (w++v) = mono e w * mono e v := by
  simp [mono]

theorem negmul (X Y : Ops R V) : (-X)*Y = -(X*Y) := LinearMap.ext fun _ => rfl

theorem mulneg (X Y : Ops R V) : X*(-Y) = -(X*Y) := LinearMap.ext fun v => map_neg X (Y v)

theorem repeat_zero {w : List I} {i : I} (hi : i ∈ w) : contract (e i) * mono e w = 0 := by
  induction w with
  | nil => simp at hi
  | cons j w ih =>
    rw [mono_cons,← mul_assoc]
    rcases List.mem_cons.mp hi with rfl|h
    · rw [contract_sq,zero_mul]
    · rw [eq_neg_of_add_eq_zero_left (contract_anticommutes (e i) (e j)),negmul,
        mul_assoc,ih h,mul_zero,neg_zero]

theorem not_nodup {w : List I} (h : ¬ w.Nodup) : mono e w = 0 := by
  induction w with
  | nil => simp at h
  | cons i w ih =>
    rw [mono_cons]
    by_cases hi : i ∈ w
    · exact repeat_zero e hi
    · rw [ih (fun hw => h (List.nodup_cons.mpr ⟨hi,hw⟩)),mul_zero]

def E (n : ℕ) : Submodule R (Ops R V) :=
  Submodule.span R {z | ∃ w : List I, n ≤ w.length ∧ mono e w = z}

theorem mono_mem {n : ℕ} (w : List I) (h : n ≤ w.length) : mono e w ∈ E e n :=
  Submodule.subset_span ⟨w,h,rfl⟩

theorem mono_single (i : I) : contract (e i) ∈ E e 1 := by
  have h := mono_mem e [i] (n:=1) le_rfl
  rw [mono_cons,mono_nil,mul_one] at h
  exact h

theorem decrease {m n : ℕ} (h : m ≤ n) : E e n ≤ E e m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact mono_mem e w (h.trans hw)

theorem product {m n : ℕ} {X Y : Ops R V} (h : X ∈ E e m) (k : Y ∈ E e n) :
    X * Y ∈ E e (m+n) := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    induction k using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨v,hv,rfl⟩ := hy
      rw [← mono_append]
      exact mono_mem e _ (by rw [List.length_append]; omega)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ha

theorem powers {m : ℕ} {X : Ops R V} (h : X ∈ E e m) (n : ℕ) : X^n ∈ E e (n*m) := by
  induction n with
  | zero => rw [zero_mul,pow_zero]; exact mono_mem e [] le_rfl
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact product e ih h

theorem end_filtration [Fintype I] {m : ℕ} (large : Fintype.card I < m) {X : Ops R V}
    (h : X ∈ E e m) : X = 0 := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact not_nodup e (fun nd => not_lt_of_ge nd.length_le_card (large.trans_le hw))
  | zero => rfl
  | add _ _ _ _ ha hb => rw [ha,hb,zero_add]
  | smul _ _ _ ha => rw [ha,smul_zero]

theorem nil [Fintype I] {m : ℕ} {X : Ops R V} (h : X ∈ E e m) (n : ℕ)
    (large : Fintype.card I < n*m) : X^n = 0 :=
  end_filtration e large (powers e h n)

#print axioms not_nodup
#print axioms product
#print axioms nil
end HigherReconstruction.Characteristic.Point
