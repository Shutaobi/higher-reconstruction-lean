import HigherReconstruction.OddRoofPolynomial

/-! Evaluation at t=1 is a genuine limit of partial sums, with a unique
result in the original normalized complex. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}

def Reaches (j : Side) (M p : ℤ) (a : ℕ → Arrays P) (f : Arrays P) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, f - ∑ i ∈ Finset.range n, a i ∈ tail P j M ((m:ℤ)+1) p

theorem partial_mem (h : Adic P j M p a₀) (m : ℕ) :
    ∑ i ∈ Finset.range m, a₀ i ∈ Pos P j M p :=
  (Pos P j M p).sum_mem (fun i _ => h.pos i)

theorem partial_diff {a : ℕ → Arrays P} {m n : ℕ} (h : ∀ i ≥ m, a i ∈ tail P j M s p)
    (hmn : m ≤ n) :
    (∑ i ∈ Finset.range n, a i) - (∑ i ∈ Finset.range m, a i) ∈ tail P j M s p := by
  rw [← Finset.sum_sdiff_eq_sub (Finset.range_mono hmn)]
  apply Submodule.sum_mem
  intro i hi
  exact h i (not_lt.mp (fun e => (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr e)))

variable [CharZero k]

theorem reaches_unique (hf : Reaches P j M p a₀ f) (ht : Reaches P j M p a₀ t) : f = t := by
  apply sub_eq_zero.mp
  apply separated P (j:=j) (M:=M) (p:=p)
  intro m
  obtain ⟨u,hu⟩ := hf m
  obtain ⟨v,hv⟩ := ht m
  have e := (tail P j M ((m:ℤ)+1) p).sub_mem
    (hu _ (le_max_left u v)) (hv _ (le_max_right u v))
  rwa [sub_sub_sub_cancel_right] at e

theorem reaches_exists (h : Adic P j M p a₀) :
    ∃ v ∈ Pos P j M p, Reaches P j M p a₀ v := by
  choose N hN using h.tends
  let x : ℕ → Pos P j M p := fun m => ⟨_,partial_mem P h (N m)⟩
  have hc : ∀ m n : ℕ, m ≤ n → x n - x m ∈ layer P j M p m := by
    intro m n hmn
    change (∑ i ∈ Finset.range (N n), a₀ i) - (∑ i ∈ Finset.range (N m), a₀ i)
      ∈ tail P j M ((m:ℤ)+1) p
    rcases le_total (N m) (N n) with h₁ | h₁
    · exact partial_diff P (hN m) h₁
    · rw [← neg_sub]
      exact Submodule.neg_mem _ (tail_mono P (show (m:ℤ)+1 ≤ n+1 by omega)
        (partial_diff P (hN n) h₁))
  obtain ⟨v,hv⟩ := realize_representatives P x hc
  refine ⟨v.val,v.property,fun m => ⟨N m,fun n hn => ?_⟩⟩
  have e : v.val - (∑ i ∈ Finset.range (N m), a₀ i) ∈ tail P j M ((m:ℤ)+1) p := hv m
  have t := (tail P j M ((m:ℤ)+1) p).sub_mem e (partial_diff P (hN m) hn)
  rwa [sub_sub_sub_cancel_right] at t

def atOne (x : coeffSpace P j M p) : Arrays P :=
  Classical.choose (reaches_exists P (j:=j) (M:=M) (p:=p) (a₀:=x.val) x.property)

theorem atOne_spec (x : coeffSpace P j M p) :
    atOne P x ∈ Pos P j M p ∧ Reaches P j M p x.val (atOne P x) :=
  Classical.choose_spec (reaches_exists P (j:=j) (M:=M) (p:=p) (a₀:=x.val) x.property)

#print axioms partial_diff
#print axioms reaches_unique
#print axioms reaches_exists
#print axioms atOne_spec
end Prism
end Taylor
end HigherReconstruction.OddRoof
