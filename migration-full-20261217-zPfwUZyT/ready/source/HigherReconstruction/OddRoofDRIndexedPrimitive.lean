import HigherReconstruction.OddRoofDRIndexedTensorCuts

/-! Primitive detection using exact cut projections on finite support.
The split injectivity hypothesis is proved at the fixed tensors by the
ordered split equivalence; it is not a premise about the differential. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct DirectSum
variable {k : Type} [CommSemiring k] (G : ℕ → Type)
  [∀ i, AddCommMonoid (G i)] [∀ i, Module k (G i)]
  (C : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r))
local notation "V" => Carrier G
local notation "id₀" => (LinearMap.id : V →ₗ[k] V)

theorem even_primitive_zero (hC : ∀ l r, Function.Injective (C l r)) (H : V →ₗ[k] V)
    (h : (deconcat (k:=k) G C).comp H =
      (TensorProduct.map H id₀ + TensorProduct.map id₀ H).comp (deconcat (k:=k) G C))
    (h0 : (projection (k:=k) G 0).comp H = 0) (h1 : (projection (k:=k) G 1).comp H = 0) :
    H=0 := by
  have e (n : ℕ) : (projection (k:=k) G n).comp H = 0 := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      cases n with
      | zero => exact h1
      | succ n =>
        apply LinearMap.ext
        intro z
        change projection (k:=k) G (n+1+1) (H z) = (0:G (n+1+1))
        apply hC (n+1) 1
        rw [map_zero]
        have cut := LinearMap.congr_fun h z
        change deconcat (k:=k) G C (H z) =
          TensorProduct.map H id₀ (deconcat (k:=k) G C z) + TensorProduct.map id₀ H (deconcat (k:=k) G C z) at cut
        have hc := congrArg (pairProjection (k:=k) G (n+1) 1) cut
        rw [map_add] at hc
        have read := LinearMap.congr_fun (projection_deconcat (k:=k) G C (n+1) 1) (H z)
        change pairProjection (k:=k) G (n+1) 1 (deconcat (k:=k) G C (H z)) =
          C (n+1) 1 (projection (k:=k) G (n+1+1) (H z)) at read
        have left (v : V ⊗[k] V) :
            pairProjection (k:=k) G (n+1) 1 (TensorProduct.map H id₀ v) = 0 := by
          rw [pairProjection,← LinearMap.comp_apply,← TensorProduct.map_comp,ih,
            TensorProduct.map_zero_left,LinearMap.zero_apply]
        have right (v : V ⊗[k] V) :
            pairProjection (k:=k) G (n+1) 1 (TensorProduct.map id₀ H v) = 0 := by
          rw [pairProjection,← LinearMap.comp_apply,← TensorProduct.map_comp,h1,
            TensorProduct.map_zero_right,LinearMap.zero_apply]
        rw [read,left,right,zero_add] at hc
        exact hc
  apply LinearMap.ext
  intro z
  apply DirectSum.ext_component k
  intro n
  exact LinearMap.congr_fun (e n) z

#print axioms even_primitive_zero
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
