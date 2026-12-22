import HigherReconstruction.OddRoofDRIndexedTaylorLift
import HigherReconstruction.OddRoofDRIndexedTensorCuts

/-! Assemble the actual finite cut formula without invoking a completed
tensor product or an unproved cofree-coalgebra universal property. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct DirectSum Classical
open Finset
set_option maxHeartbeats 460000
set_option Elab.async false

variable {k : Type} [CommSemiring k] (E : ℕ → Type)
  [∀ n, AddCommMonoid (E n)] [∀ n, Module k (E n)]
  (C : ∀ n (a : Fin (n+1)), E n →ₗ[k] (E a.val ⊗[k] E (n-a.val)))

local notation "VE" => Carrier E
local notation "ιE" => DirectSum.lof k ℕ E

def sourceColumn (n : ℕ) : E n →ₗ[k] (VE ⊗[k] VE) :=
  ∑ a : Fin (n+1), (TensorProduct.map (ιE a.val) (ιE (n-a.val))).comp (C n a)

def sourceDirect : VE →ₗ[k] (VE ⊗[k] VE) :=
  DirectSum.toModule k ℕ (VE ⊗[k] VE) (sourceColumn E C)

theorem sourceDirect_column (n : ℕ) (x : E n) :
    sourceDirect E C (ιE n x) =
      ∑ a : Fin (n+1), TensorProduct.map (ιE a.val) (ιE (n-a.val)) (C n a x) := by
  rw [sourceDirect, DirectSum.toModule_lof,sourceColumn]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply]

variable (G : ℕ → Type) [∀ m, AddCommMonoid (G m)] [∀ m, Module k (G m)]
  (F : ∀ n m, E n →ₗ[k] G m)
local notation "F₀" => taylorTotal E G F
local notation "πG" => projection (k:=k) G
local notation "π₂G" => pairProjection (k:=k) G

theorem taylorTotal_pair (short : ∀ n m, n<m → F n m=0)
    (i j l r : ℕ) (z : E i ⊗[k] E j) :
    π₂G l r (TensorProduct.map F₀ F₀ (TensorProduct.map (ιE i) (ιE j) z)) =
      TensorProduct.map (F i l) (F j r) z := by
  unfold pairProjection
  rw [TensorProduct.map_map F₀ F₀ (ιE i) (ιE j),
    TensorProduct.map_map, taylorTotal_block E G F short,taylorTotal_block E G F short]

theorem taylorTotal_coalgebra
    (short : ∀ n m, n<m → F n m=0)
    (D : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r))
    (split : ∀ n l r (x : E n), D l r (F n (l+r) x) =
      ∑ a : Fin (n+1), TensorProduct.map (F a.val l) (F (n-a.val) r) (C n a x)) :
    (deconcat (k:=k) G D).comp F₀ = (TensorProduct.map F₀ F₀).comp (sourceDirect E C) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  apply pairProjection_ext (k:=k) G
  intro l r
  change ((π₂G l r).comp (deconcat (k:=k) G D)) (F₀ (ιE n x)) =
    π₂G l r (TensorProduct.map F₀ F₀ (sourceDirect E C (ιE n x)))
  rw [projection_deconcat, LinearMap.comp_apply,taylorTotal_read E G F short,
    split,sourceDirect_column,map_sum,map_sum]
  exact sum_congr rfl (fun a _ => (taylorTotal_pair E G F short _ _ l r (C n a x)).symm)

#print axioms sourceDirect_column
#print axioms taylorTotal_pair
#print axioms taylorTotal_coalgebra
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
