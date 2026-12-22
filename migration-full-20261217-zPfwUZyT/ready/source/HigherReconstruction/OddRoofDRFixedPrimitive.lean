import HigherReconstruction.OddRoofDRTargetFixedCut

/-! Length-one detection in the checked signed-invariant coalgebra. Here the
relative identity is still a premise, to be filled by the actual Taylor
map and the checked source and target co-Leibniz laws. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.FixedPrimitive
open TargetAction InvariantCut
open scoped TensorProduct Classical
variable {k : Type} [Field k] [CharZero k] (G H : ℤ → Type)
  [∀ d, AddCommGroup (G d)] [∀ d, Module k (G d)]
  [∀ d, AddCommGroup (H d)] [∀ d, Module k (H d)]

local notation "J" => InvariantCut.fixed (k:=k) G
local notation "K" => InvariantCut.fixed (k:=k) H

abbrev SourceCut := (n : ℕ) → (a : Fin (n+1)) →
  J n →ₗ[k] (J a.val ⊗[k] J (n-a.val))

def oneCut (m : ℕ) : K (1+(m+1)) →ₗ[k] (K 1 ⊗[k] K (m+1)) :=
  InvariantCut.fixedCut H

def rhs (C : SourceCut (k:=k) G) (F B : (n m : ℕ) → J n →ₗ[k] K m) (n m : ℕ) (x : J n) :
    K 1 ⊗[k] K (m+1) := by
  exact ∑ a : Fin (n+1),
    (TensorProduct.map (B a.val 1) (F (n-a.val) (m+1)) (C n a x) +
     TensorProduct.map ((F a.val 1).comp (TargetInvariant.parityFixed (k:=k) G a.val))
       (B (n-a.val) (m+1)) (C n a x))

def Relative (C : SourceCut (k:=k) G) (F B : (n m : ℕ) → J n →ₗ[k] K m) : Prop :=
  ∀ (n m : ℕ) (x : J n), oneCut H m (B n (1+(m+1)) x) = rhs G H C F B n m x

theorem split_injective (l r : ℕ) :
    Function.Injective (fixedCut (k:=k) (a:=l) (b:=r) H) := by
  intro x y h
  apply Subtype.ext
  apply (OrbitSplit.split H l r).injective
  rw [← fixedCut_read H x,← fixedCut_read H y,h]

theorem detected_at_one (C : SourceCut (k:=k) G) {F B : (n m : ℕ) → J n →ₗ[k] K m}
    (h : Relative G H C F B) (core : ∀ n, B n 1 = 0) :
    ∀ m n, B n (m+1) = 0 := by
  intro m
  induction m with
  | zero => exact core
  | succ m ih =>
    intro n
    have hm : m.succ + 1 = 1+(m+1) := by omega
    rw [hm]
    apply LinearMap.ext
    intro x
    apply split_injective H 1 (m+1)
    change oneCut H m (B n (1+(m+1)) x) = _
    rw [LinearMap.zero_apply,map_zero,h n m x]
    unfold rhs
    apply Finset.sum_eq_zero
    intro a _
    simp only [core a.val,ih (n-a.val),TensorProduct.map_zero_left,
      TensorProduct.map_zero_right,LinearMap.zero_apply,add_zero]

#print axioms detected_at_one
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.FixedPrimitive
