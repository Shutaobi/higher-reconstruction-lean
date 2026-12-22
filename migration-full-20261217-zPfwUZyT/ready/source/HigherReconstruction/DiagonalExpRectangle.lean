import Mathlib.Algebra.Module.Submodule.LinearMap
import HigherReconstruction.DiagonalExpRecursion

/-!
# A finite triangle of terms equals the rectangle when the factors expire
-/
noncomputable section
namespace HigherReconstruction.Characteristic.FlowExp
open Finset
variable {k U V W : Type*} [Field k] [CharZero k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (P : Module.End k U) (Q : Module.End k V) (D : Module.End k W)
    (f : U →ₗ[k] V →ₗ[k] W)
    (u : U) (v : V) (w : W) (t : k)

variable {N : ℕ}

omit [CharZero k] in
theorem rectangle (x : ℕ → U) (y : ℕ → V)
    (hx : ∀ n, N < n → x n = 0) (hy : ∀ n, N < n → y n = 0) :
    (∑ n ∈ range (2*N+1), convolution f x y n) =
      f (∑ i ∈ range (N+1), x i) (∑ j ∈ range (N+1), y j) := by
  let S := range (N+1) ×ˢ range (N+1)
  let deg (ij : ℕ × ℕ) := ij.1 + ij.2
  let F (ij : ℕ × ℕ) := f (x ij.1) (y ij.2)
  have hs : ∀ i ∈ S, deg i ∈ range (2*N+1) := by
    intro i h
    simp only [S,mem_product,mem_range] at h
    rw [mem_range]; dsimp only [deg]; omega
  calc
    _ = ∑ n ∈ range (2*N+1), ∑ i ∈ S with deg i = n, F i := by
      apply sum_congr rfl
      intro n _
      symm
      apply sum_subset
      · intro i h
        exact mem_antidiagonal.mpr (mem_filter.mp h).2
      intro i hi h
      have hn : i ∉ S := fun h' => h (mem_filter.mpr ⟨h',mem_antidiagonal.mp hi⟩)
      by_cases a : N < i.1
      · dsimp only [F]; rw [hx _ a,map_zero,LinearMap.zero_apply]
      have b : N < i.2 := by
        simp only [S,mem_product,mem_range] at hn
        omega
      dsimp only [F]; rw [hy _ b,map_zero]
    _ = ∑ i ∈ S, F i := sum_fiberwise_of_maps_to hs _
    _ = _ := by
      rw [Finset.sum_product]
      simp only [F,map_sum,LinearMap.sum_apply]
      exact Finset.sum_comm

def Exp (P : Module.End k U) (u : U) (t : k) (N : ℕ) := ∑ n ∈ range (N+1), term P u t n

def Stops (P : Module.End k U) (u : U) (N : ℕ) := ∀ n, N < n → (⇑P)^[n] u = 0

variable {P Q D f u v}

omit [CharZero k] in
theorem stopped (h : Stops P u N) (n : ℕ) (hn : N < n) : term P u t n = 0 := by
  rw [term,h n hn,smul_zero]

theorem exp_mul (h : Leibniz P Q D f u v) (hx : Stops P u N) (hy : Stops Q v N)
    (hz : Stops D (f u v) N) : Exp D (f u v) t N = f (Exp P u t N) (Exp Q v t N) := by
  have e : Exp D (f u v) t N = Exp D (f u v) t (2*N) := by
    apply sum_subset (Finset.range_mono (by omega))
    intro n _ hn
    exact stopped t hz n (by rw [mem_range] at hn; omega)
  rw [e,Exp]
  simp_rw [term_convolution t h]
  exact rectangle f _ _ (stopped t hx) (stopped t hy)

#print axioms rectangle
#print axioms exp_mul
end HigherReconstruction.Characteristic.FlowExp
end
