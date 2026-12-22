import HigherReconstruction.DiagonalKellerNativeHochBarSideAddPhase21

/-! The generic four-level tensor twist used by the literal exterior
B face. No graph-indexed face or degree conversion is elaborated in
this file. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u
variable {k : Type u} [Field k]

theorem nativeKellerMixedBarExteriorBPhaseTensor21 {O : Type*} {A : Type*} {P : Type*}
    {B : Type*} {B' : Type*} {R : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup A] [Module k A] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B'] [AddCommGroup R] [Module k R]
    (d : ℤ) (o : O →ₗ[k] O) (a₀ : A →ₗ[k] A) (p : P →ₗ[k] P) (f : B →ₗ[k] B') (r : R →ₗ[k] R) :
    TensorProduct.map o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map p (twist d f))) r) =
      twist d (TensorProduct.map o (TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map p f)) r)) := by
  let u₀ := TensorProduct.map p f
  let u₁ := TensorProduct.map a₀ u₀
  let u₂ := TensorProduct.map u₁ r
  have h₀ : TensorProduct.map p (twist d f)=twist d u₀ :=
    nativeKellerBarTensorMap_twistRight21 d p f
  have h₁ : TensorProduct.map a₀ (TensorProduct.map p (twist d f))=twist d u₁ :=
    (congrArg (fun g => TensorProduct.map a₀ g) h₀).trans
      (nativeKellerBarTensorMap_twistRight21 d a₀ u₀)
  have h₂ : TensorProduct.map (TensorProduct.map a₀ (TensorProduct.map p (twist d f))) r=twist d u₂ :=
    (congrArg (fun g => TensorProduct.map g r) h₁).trans
      (nativeKellerBarTensorMap_twistLeft21 d u₁ r)
  exact (congrArg (fun g => TensorProduct.map o g) h₂).trans
    (nativeKellerBarTensorMap_twistRight21 d o u₂)

#print axioms nativeKellerMixedBarExteriorBPhaseTensor21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
