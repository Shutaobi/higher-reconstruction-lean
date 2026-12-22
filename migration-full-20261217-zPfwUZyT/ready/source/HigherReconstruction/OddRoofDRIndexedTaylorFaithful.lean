import HigherReconstruction.OddRoofDRIndexedTensorRead
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Detect square zero of a source coderivation by a triangular Taylor
intertwiner. Only the diagonal (not a quasi-inverse of the entire series)
must be faithful. Positive diagonal faithfulness follows from the singleton
case by comparing the (m,1)-cut and eliminating all off-length summands. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct DirectSum Classical
open Finset
set_option maxHeartbeats 500000
set_option Elab.async false

variable {k : Type} [Field k]

private theorem tensor_faithful {U V X Y : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y]
    [Module k U] [Module k V] [Module k X] [Module k Y]
    {f : U →ₗ[k] V} {g : X →ₗ[k] Y} (p : Function.Injective f)
    (q : Function.Injective g) : Function.Injective (TensorProduct.map f g) := by
  obtain ⟨f',hf⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr p)
  obtain ⟨g',hg⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr q)
  intro x y e
  have h := congrArg (TensorProduct.map f' g') e
  rw [TensorProduct.map_map, TensorProduct.map_map, hf, hg, TensorProduct.map_id] at h
  exact h

variable (E G : ℕ → Type)
  [∀ n, AddCommGroup (E n)] [∀ n, AddCommGroup (G n)]
  [∀ n, Module k (E n)] [∀ n, Module k (G n)]
  (C : ∀ n (a : Fin (n+1)), E n →ₗ[k] (E a.val ⊗[k] E (n-a.val)))
  (F : ∀ n m, E n →ₗ[k] G m)
  (D : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r))
  (short : ∀ n m, n<m → F n m=0)
  (split : ∀ n l r (x : E n), D l r (F n (l+r) x) =
    ∑ a : Fin (n+1), TensorProduct.map (F a.val l) (F (n-a.val) r) (C n a x))

include short split in
theorem diagonal_cut (m : ℕ) (x : E (m+1)) :
    D m 1 (F (m+1) (m+1) x) =
      TensorProduct.map (F m m) (F (m+1-m) 1)
        (C (m+1) ⟨m,by omega⟩ x) := by
  rw [split]
  let t : Fin (m+1+1) := ⟨m,by omega⟩
  rw [sum_eq_single t]
  · intro a _ hne
    have h : a.val ≠ m := fun h => hne (Fin.ext h)
    by_cases lt : a.val < m
    · rw [short a.val m lt, TensorProduct.map_zero_left,LinearMap.zero_apply]
    · rw [short (m+1-a.val) 1 (by omega),TensorProduct.map_zero_right,LinearMap.zero_apply]
  · simp

include short split in
theorem diagonal_faithful (hc : ∀ n a, Function.Injective (C n a))
    (h₁ : Function.Injective (F 1 1)) (n : ℕ) :
    Function.Injective (F (n+1) (n+1)) := by
  induction n with
  | zero => exact h₁
  | succ n ih =>
    intro x y e
    have h := congrArg (D (n+1) 1) e
    rw [diagonal_cut E G C F D short split, diagonal_cut E G C F D short split] at h
    have hlast : Function.Injective (F (n+1+1-(n+1)) 1) := by
      rw [show n+1+1-(n+1)=1 by omega]
      exact h₁
    exact hc (n+1+1) ⟨n+1,by omega⟩ (tensor_faithful ih hlast h)

#print axioms diagonal_cut
#print axioms diagonal_faithful
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
