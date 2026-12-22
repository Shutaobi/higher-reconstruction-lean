import HigherReconstruction.DiagonalNormalFree
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Small
variable {I : Type} [Fintype I] [DecidableEq I]
namespace Cell

def bump (m : Cell I n) (i : Option I) (h : i=none → m.count none=0) : Cell I (n+1) :=
  ⟨fun j => m.count j + if j=i then 1 else 0,by
    constructor
    · dsimp only
      by_cases e : i=none
      · simp [e,h e]
      · rw [if_neg (Ne.symm e),add_zero]
        exact m.once
    · rw [sum_add_distrib,m.size,sum_ite_eq',if_pos (mem_univ i)]⟩

def add (m : Cell I n) (i : I) := m.bump (some i) (by simp)

theorem bump_count (m : Cell I n) (i : Option I) (h : i=none → m.count none=0) (j : Option I) :
    (m.bump i h).count j = m.count j + if j=i then 1 else 0 := rfl

@[simp] theorem add_count (m : Cell I n) (i : I) (j : Option I) :
    (m.add i).count j = m.count j + if j=some i then 1 else 0 := rfl

@[simp] theorem add_same (m : Cell I n) (i : I) :
    (m.add i).count (some i) = m.count (some i)+1 := by rw [add_count,if_pos rfl]

theorem bump_pos (m : Cell I n) (i : Option I) (h : i=none → m.count none=0) :
    0 < (m.bump i h).count i := by rw [bump_count,if_pos rfl];omega

theorem add_pos (m : Cell I n) (i : I) : 0 < (m.add i).count (some i) :=
  m.bump_pos _ _

theorem prune_bump (m : Cell I n) (i : Option I) (h : i=none → m.count none=0)
    (q : 0 < (m.bump i h).count i) : (m.bump i h).prune i q = m := by
  apply Cell.ext
  funext j
  rw [prune_count]
  by_cases e : j=i
  · rw [e,Function.update_self,bump_count,if_pos rfl];omega
  · rw [Function.update_of_ne e,bump_count,if_neg e,add_zero]

theorem prune_add (m : Cell I n) (i : I) (q : 0 < (m.add i).count (some i)) :
    (m.add i).prune (some i) q = m := m.prune_bump _ _ _

theorem add_prune (m : Cell I (n+1)) (i : I) (q : 0 < m.count (some i)) :
    (m.prune (some i) q).add i = m := by
  apply Cell.ext
  funext j
  rw [add_count,prune_count]
  by_cases e : j=some i
  · rw [e,Function.update_self,if_pos rfl];omega
  · rw [Function.update_of_ne e,if_neg e,add_zero]

theorem prune_other (m : Cell I (n+1)) (i : I) (j : Option I) (h : j≠some i)
    (q : 0 < m.count j) (q' : 0 < (m.add i).count j) :
    (m.add i).prune j q' = (m.prune j q).add i := by
  apply Cell.ext
  funext t
  rw [prune_count,add_count (m.prune j q) i,prune_count]
  by_cases e : t=j
  · rw [e,Function.update_self,Function.update_self,add_count,if_neg h,add_zero,add_zero]
  · rw [Function.update_of_ne e,Function.update_of_ne e,add_count]

def blank (I : Type) [Fintype I] : Cell I 0 := ⟨0,by simp⟩

omit [DecidableEq I] in
theorem blank_eq (m : Cell I 0) : m = blank I := by
  apply Cell.ext
  funext c
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp m.size c (mem_univ _)

omit [DecidableEq I] in
theorem card_none (m : Cell I n) (h : ∀ i, m.count (some i)=0) : m.count none = n := by
  have e := m.size
  simpa only [Fintype.sum_option,h,sum_const_zero,add_zero,zero_add] using e

theorem period_eq (m : Cell I 1) (h : ∀ i, m.count (some i)=0) :
    m = (blank I).bump none (by intro; rfl) := by
  apply Cell.ext
  funext c
  rw [bump_count]
  cases c with
  | none => rw [if_pos rfl,m.card_none h];rfl
  | some i => rw [h,if_neg (by simp)];rfl

#print axioms prune_bump
#print axioms prune_other
#print axioms period_eq
end Cell
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Small
variable {I : Type} [Fintype I] [DecidableEq I]

variable (σ : A →ₐ[k] A) (v : Option I → A)

def unitAt (m : Cell I n) : (A ⊗[k] A) →ₗ[k] Space k A I n := Finsupp.lsingle m

omit [DecidableEq I] in
theorem unit_single (m : Cell I n) (x y : A) :
    unitAt m (x ⊗ₜ[k] y) = single m x y := rfl

omit [DecidableEq I] in
theorem on_unit {W : Type} [AddCommGroup W] [Module k W]
    (f : Cell I n → (A ⊗[k] A) →ₗ[k] W) (m : Cell I n) (z : A ⊗[k] A) :
    extend f (unitAt m z) = f m z := by rw [extend,unitAt,Finsupp.lsingle_apply,Finsupp.lsum_single]

theorem on_lower (m : Cell I (n+1)) (c : Option I) (h : 0 < m.count c) (z : A ⊗[k] A) :
    lower σ v m c z = unitAt (m.prune c h) (coeff σ (v c) (τ m c) z) := by
  rw [lower,dif_pos h]
  rfl

theorem on_none (m : Cell I (n+1)) (c : Option I) (h : ¬ 0 < m.count c) (z : A ⊗[k] A) :
    lower σ v m c z = 0 := by rw [lower,dif_neg h,LinearMap.zero_apply]

theorem on_diff (m : Cell I (n+1)) (z : A ⊗[k] A) :
    D σ v n (unitAt m z) = ∑ c, lower σ v m c z := by
  rw [D,on_unit,LinearMap.sum_apply]

def raise (H : Module.End k (A ⊗[k] A)) (i : I) (n : ℕ) :
    Space k A I n →ₗ[k] Space k A I (n+1) :=
  extend fun m => (unitAt (m.add i)).comp H

theorem on_raise (H : Module.End k (A ⊗[k] A)) (i : I) (m : Cell I n) (z : A ⊗[k] A) :
    raise H i n (unitAt m z) = unitAt (m.add i) (H z) := by
  rw [raise,on_unit,LinearMap.comp_apply]

/-- All elementary contractions are coefficientwise statements, not
a postulated contracting homotopy on the global resolution. -/
def Anti (i : I) (H : Module.End k (A ⊗[k] A)) : Prop :=
  ∀ (c : Option I) (t : k) (z : A ⊗[k] A),
    coeff σ (v c) t (H z) + H (coeff σ (v c) t z) = if c=some i then z else 0

theorem opposite_lower {i : I} {H : Module.End k (A ⊗[k] A)} (anti : Anti σ v i H)
    (m : Cell I (n+1)) (z : A ⊗[k] A) (c : Option I) (e : c ≠ some i) :
    lower σ v (m.add i) c (H z) + raise H i n (lower σ v m c z) = 0 := by
  have hc : (m.add i).count c = m.count c := by rw [Cell.add_count,if_neg e,add_zero]
  by_cases h : 0 < m.count c
  · have g : 0 < (m.add i).count c := by rwa [hc]
    have ht : τ (k:=k) (m.add i) c = τ m c := by simp [τ]
    rw [on_lower _ _ _ _ g,on_lower _ _ _ _ h,on_raise,m.prune_other i c e h g,ht,
      ← map_add,anti,if_neg e,map_zero]
  · rw [on_none _ _ _ _ (by rw [hc];exact h),on_none _ _ _ _ h,map_zero,zero_add]

theorem same_lower {i : I} {H : Module.End k (A ⊗[k] A)} (anti : Anti σ v i H)
    (m : Cell I (n+1)) (z : A ⊗[k] A) (h : 0 < m.count (some i)) :
    lower σ v (m.add i) (some i) (H z) + raise H i n (lower σ v m (some i) z) =
      unitAt m z := by
  have ht : τ (k:=k) (m.add i) (some i) = τ m (some i) := by simp [τ]
  rw [on_lower _ _ _ _ (m.add_pos i),on_lower _ _ _ _ h,on_raise,m.prune_add,
    m.add_prune,ht,← map_add,anti,if_pos rfl]

#print axioms opposite_lower
#print axioms same_lower
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
