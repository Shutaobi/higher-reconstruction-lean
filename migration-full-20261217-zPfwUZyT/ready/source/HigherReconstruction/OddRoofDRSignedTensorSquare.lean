import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! A signed odd coderivation has a genuinely even square.
This is a finite, exact tensor calculation; it does not assert any
particular normalized cochain operator preserves the cuts. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open scoped TensorProduct
section TensorAlgebra
variable {k V : Type} [Field k] [AddCommMonoid V] [Module k V]
local notation "id₀" => (LinearMap.id : V →ₗ[k] V)

theorem signed_tensor_square (D S : Module.End k V) (hS : S.comp S = id₀)
    (hAnti : D.comp S = (-1:k) • (S.comp D)) :
    (TensorProduct.map D id₀ + TensorProduct.map S D).comp
      (TensorProduct.map D id₀ + TensorProduct.map S D) =
        TensorProduct.map (D.comp D) id₀ + TensorProduct.map id₀ (D.comp D) := by
  have cancel (a b c : Module.End k (V ⊗[k] V)) :
      (a + (-1:k) • c) + (c+b) = a+b := by
    have h : (-1:k) • c + c = 0 := by
      calc
        _ = ((-1:k)+1) • c := by rw [add_smul,one_smul]
        _ = _ := by rw [neg_add_cancel,zero_smul]
    calc
      _ = a + (((-1:k) • c + c) + b) := by ac_rfl
      _ = _ := by rw [h,zero_add]
  rw [LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add]
  simp only [← TensorProduct.map_comp,
    LinearMap.id_comp,LinearMap.comp_id,hS,hAnti,TensorProduct.map_smul_left]
  exact cancel _ _ _

theorem even_square_coLeibniz (Δ : V →ₗ[k] V ⊗[k] V) (D S : Module.End k V)
    (hS : S.comp S = id₀) (hAnti : D.comp S = (-1:k) • (S.comp D))
    (hD : Δ.comp D = (TensorProduct.map D id₀ + TensorProduct.map S D).comp Δ) :
    Δ.comp (D.comp D) =
      (TensorProduct.map (D.comp D) id₀ + TensorProduct.map id₀ (D.comp D)).comp Δ := by
  let L : Module.End k (V ⊗[k] V) := TensorProduct.map D id₀ + TensorProduct.map S D
  have h : Δ.comp D = L.comp Δ := hD
  calc
    Δ.comp (D.comp D) = (Δ.comp D).comp D := rfl
    _ = (L.comp Δ).comp D := congrArg (fun F : V →ₗ[k] (V ⊗[k] V) => F.comp D) h
    _ = L.comp (Δ.comp D) := rfl
    _ = L.comp (L.comp Δ) := congrArg (fun F : V →ₗ[k] (V ⊗[k] V) => L.comp F) h
    _ = (L.comp L).comp Δ := rfl
    _ = _ := congrArg (fun F : Module.End k (V ⊗[k] V) => F.comp Δ)
      (signed_tensor_square D S hS hAnti)
end TensorAlgebra

#print axioms signed_tensor_square
#print axioms even_square_coLeibniz
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
