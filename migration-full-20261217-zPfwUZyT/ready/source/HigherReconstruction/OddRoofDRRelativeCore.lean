import HigherReconstruction.OddRoofDROrbitSplit

/-! Length-one detection for a relative coderivation, checked using the
actual ordered-split equivalence on the graded target tensors. The
relative identity is a premise; this module does not supply particular Qs. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.RelativeCore
open Finset
open TargetAction
open scoped TensorProduct DirectSum Classical
variable {k : Type} [Field k] (G H : ℤ → Type)
  [∀ d, AddCommGroup (G d)] [∀ d, Module k (G d)]
  [∀ d, AddCommGroup (H d)] [∀ d, Module k (H d)]

abbrev Interior (n : ℕ) := { a : Fin (n+1) // 0 < a.val ∧ a.val < n }

def sourceSplit (n : ℕ) (a : Interior n) :
    Tensor (k:=k) G n ≃ₗ[k]
      Tensor (k:=k) G a.val.val ⊗[k] Tensor (k:=k) G (n-a.val.val) :=
  OrderedSplit.along (fun _ : Fin n => Graded G)
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.val.is_lt))))

variable (F D : (n m : ℕ) → Tensor (k:=k) G n →ₗ[k] Tensor (k:=k) H m)

/-- The sign from applying a graded map on the second factor may be included
before splitting, without altering the primitive-detection argument. -/
def RelativeHead (sign : (n : ℕ) → Interior n → Tensor (k:=k) G n →ₗ[k] Tensor (k:=k) G n) : Prop :=
  ∀ (n m : ℕ) (x : Tensor (k:=k) G n),
    OrbitSplit.split H 1 (m+1) (D n (1+(m+1)) x) =
      ∑ a : Interior n, (
        TensorProduct.map (D a.val.val 1) (F (n-a.val.val) (m+1))
          (sourceSplit G n a x) +
        TensorProduct.map (F a.val.val 1) (D (n-a.val.val) (m+1))
          (sourceSplit G n a (sign n a x)))

/-- A relative coderivation into the positive-length target is detected by
its actual length-one projection. Only split 1|m is needed, and its
injectivity is the checked tensor equivalence, not an extra premise. -/
theorem relative_zero
    (sign : (n : ℕ) → Interior n → Tensor (k:=k) G n →ₗ[k] Tensor (k:=k) G n)
    (h : RelativeHead G H F D sign) (core : ∀ n, D n 1 = 0) :
    ∀ m n, D n (m+1) = 0 := by
  intro m
  induction m with
  | zero => exact core
  | succ m ih =>
    intro n
    have ha : m.succ + 1 = 1+(m+1) := by omega
    rw [ha]
    apply LinearMap.ext
    intro x
    apply (OrbitSplit.split H 1 (m+1)).injective
    rw [LinearMap.zero_apply,map_zero,h n m x]
    apply sum_eq_zero
    intro a _
    rw [core a.val.val,ih (n-a.val.val),TensorProduct.map_zero_left,
      TensorProduct.map_zero_right,LinearMap.zero_apply,LinearMap.zero_apply,add_zero]

#print axioms relative_zero
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.RelativeCore
