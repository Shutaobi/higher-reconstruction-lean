import HigherReconstruction.OddRoofDRIndexedTaylorCoalgebra

/-! The sum over cut positions used by the Taylor lift is literally the
antidiagonal deconcatenation once each summand is transported to its
ordered pair of lengths. This permits reuse of the signed binary glue. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct DirectSum Classical
open Finset
set_option maxHeartbeats 480000
set_option Elab.async false

variable {k : Type} [CommSemiring k] (E : ℕ → Type)
  [∀ n, AddCommMonoid (E n)] [∀ n, Module k (E n)]
local notation "ιE" => DirectSum.lof k ℕ E
local notation "πE" => projection (k:=k) E
local notation "π₂" => pairProjection (k:=k) E

private theorem project_include (i : ℕ) :
    (πE i).comp (ιE i) = (LinearMap.id : E i →ₗ[k] E i) := by
  apply LinearMap.ext
  intro x
  exact DirectSum.component.lof_self k _ _

private theorem project_missed {i j : ℕ} (h : i ≠ j) :
    (πE j).comp (ιE i) = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,projection,DirectSum.component.of,dif_neg h,LinearMap.zero_apply]

theorem missed_cut {a b l r : ℕ} (h : a≠l ∨ b≠r) (z : E a ⊗[k] E b) :
    π₂ l r (TensorProduct.map (ιE a) (ιE b) z) = 0 := by
  rw [pairProjection,TensorProduct.map_map]
  rcases h with h | h
  · rw [project_missed E h,TensorProduct.map_zero_left,LinearMap.zero_apply]
  · rw [project_missed E h,TensorProduct.map_zero_right,LinearMap.zero_apply]

variable (D : ∀ l r : ℕ, E (l+r) →ₗ[k] (E l ⊗[k] E r))

theorem placed_cut {a b l r : ℕ} (ha : a=l) (hb : b=r) (n : ℕ) (z : E n) :
    π₂ l r (TensorProduct.map (ιE a) (ιE b) (inputCut E D n a b z)) =
      inputCut E D n l r z := by
  subst a
  subst b
  rw [pairProjection,TensorProduct.map_map,project_include,project_include,
    TensorProduct.map_id,LinearMap.id_apply]

theorem sourceDirect_eq
    (C : ∀ n (a : Fin (n+1)), E n →ₗ[k] (E a.val ⊗[k] E (n-a.val)))
    (localCut : ∀ n (a : Fin (n+1)), C n a = inputCut E D n a.val (n-a.val)) :
    sourceDirect E C = deconcat E D := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro z
  apply pairProjection_ext (k:=k) E
  intro l r
  change π₂ l r (sourceDirect E C (ιE n z)) = π₂ l r (deconcat E D (ιE n z))
  rw [sourceDirect_column,map_sum,deconcat_on_length]
  by_cases e : n=l+r
  · let t : Fin (n+1) := ⟨l,by omega⟩
    rw [sum_eq_single t]
    · rw [localCut]
      exact placed_cut E D (show t.val=l by rfl) (by dsimp [t];omega) n z
    · intro a _ h
      exact missed_cut E (Or.inl (fun u => h (Fin.ext u))) _
    · simp
  · rw [inputCut_other E D e]
    apply sum_eq_zero
    intro a _
    have h : a.val ≠ l ∨ n - a.val ≠ r := by omega
    exact missed_cut E h _

#print axioms missed_cut
#print axioms placed_cut
#print axioms sourceDirect_eq
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
