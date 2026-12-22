import HigherReconstruction.OddRoofDRIndexedTensorRead

/-! Componentwise signed tensor boundary, generic only in the length-indexed
fibers; every component formula is separately verified on the actual target. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct
set_option maxHeartbeats 500000
set_option Elab.async false
variable {k : Type} [CommSemiring k] (G : ℕ → Type)
  [∀ i, AddCommMonoid (G i)] [∀ i, Module k (G i)]
local notation "V" => Carrier G
local notation "π₁" => projection (k:=k) G
local notation "π₂" => pairProjection (k:=k) G
local notation "id₀" => (LinearMap.id : V →ₗ[k] V)

private theorem boundary_observe (l r : ℕ) (F H : V →ₗ[k] V) (t : V ⊗[k] V) :
    π₂ l r (TensorProduct.map F H t) =
      TensorProduct.map ((π₁ l).comp F) ((π₁ r).comp H) t :=
  TensorProduct.map_map (π₁ l) (π₁ r) F H t

private theorem boundary_carry {l r a b : ℕ}
    (F : G a →ₗ[k] G l) (H : G b →ₗ[k] G r) (t : V ⊗[k] V) :
    TensorProduct.map F H (π₂ a b t) =
      TensorProduct.map (F.comp (π₁ a)) (H.comp (π₁ b)) t :=
  TensorProduct.map_map F H (π₁ a) (π₁ b) t

theorem boundary_projected (D S : V →ₗ[k] V) {l r a b : ℕ}
    (DL : G a →ₗ[k] G l) (DR : G b →ₗ[k] G r)
    (SL : G l →ₗ[k] G l)
    (hL : (π₁ l).comp D = DL.comp (π₁ a))
    (hR : (π₁ r).comp D = DR.comp (π₁ b))
    (hS : (π₁ l).comp S = SL.comp (π₁ l))
    (t : V ⊗[k] V) :
    π₂ l r (((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) t) =
      TensorProduct.map DL (LinearMap.id : G r →ₗ[k] G r) (π₂ a r t) +
        TensorProduct.map SL DR (π₂ l b t) := by
  calc
    _ = π₂ l r (TensorProduct.map D id₀ t) +
          π₂ l r (TensorProduct.map S D t) := by rw [LinearMap.add_apply,map_add]
    _ = TensorProduct.map (DL.comp (π₁ a)) (π₁ r) t +
          TensorProduct.map (SL.comp (π₁ l)) (DR.comp (π₁ b)) t := by
      rw [boundary_observe,boundary_observe,hL,hR,hS,LinearMap.comp_id]
    _ = _ := by rw [boundary_carry,boundary_carry,LinearMap.id_comp]

#print axioms boundary_projected
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
