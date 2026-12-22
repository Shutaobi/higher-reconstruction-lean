import HigherReconstruction.HRFormsPointZero

/-! Evaluating the sole residual scalar equation on the actual levelwise
coefficients. Uses linear equivalences, not cancellation by tensoring
with an unspecified nonzero form. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {m : ℕ}
set_option maxHeartbeats 620000

namespace Ops
variable (A : Ops k)

def inputScalar (m : ℕ) :
    ((A.D 1).G m ⊗[k] ↥(piece k 0 0)) ≃ₗ[k] (A.D 1).G m :=
  (TensorProduct.congr (LinearEquiv.refl k _) (asScalar k)).trans
    (TensorProduct.rid k _)

def outputScalar (m : ℕ) :
    ((A.D 2).G m ⊗[k] Forms k 0) ≃ₗ[k] (A.D 2).G m :=
  (TensorProduct.congr (LinearEquiv.refl k _) (point k).toLinearEquiv).trans
    (TensorProduct.rid k _)

theorem inputScalar_at (z : (A.D 1).G m) (a : piece k 0 0) :
    A.inputScalar m (z ⊗ₜ[k] a) = point k a.val • z := by
  rw [inputScalar,LinearEquiv.trans_apply,TensorProduct.congr_tmul,TensorProduct.rid_tmul]
  rfl

theorem outputScalar_at (z : (A.D 2).G m) (a : Forms k 0) :
    A.outputScalar m (z ⊗ₜ[k] a) = point k a • z := by
  rw [outputScalar,LinearEquiv.trans_apply,TensorProduct.congr_tmul,TensorProduct.rid_tmul]
  rfl

theorem unary_scalar (x : (A.D 1).G m ⊗[k] ↥(piece k 0 0)) :
    A.outputScalar m ((A.δ 0 m).rTensor (Forms k 0)
      ((piece k 0 0).subtype.lTensor ((A.D 1).G m) x)) =
    A.δ 0 m (A.inputScalar m x) := by
  induction x with
  | zero => simp
  | add _ _ e f => simp only [map_add,e,f]
  | tmul z a =>
    rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,outputScalar_at,inputScalar_at,map_smul]
    rfl

theorem binary_scalar (x y : (A.D 1).G m ⊗[k] ↥(piece k 0 0)) :
    A.outputScalar m (binary 0 0 0 0 (A.B 0 0 m) x y) =
      A.B 0 0 m (A.inputScalar m x) (A.inputScalar m y) := by
  induction x with
  | zero => simp
  | add _ _ s t => simp only [map_add,LinearMap.add_apply,s,t]
  | tmul z a =>
    induction y with
    | zero => simp
    | add _ _ s t => simp only [map_add,s,t]
    | tmul w b =>
      rw [binary_pure,show χ k (0*0) = 1 by simp [χ],one_smul,
        outputScalar_at,map_mul,inputScalar_at,inputScalar_at]
      let L : (A.D 1).G m →ₗ[k] (A.D 1).G m →ₗ[k] (A.D 2).G m := A.B 0 0 m
      let ca : k := point k a.val
      let cb : k := point k b.val
      change (ca * cb) • L z w = L (ca • z) (cb • w)
      calc
        (ca * cb) • L z w = ca • (cb • L z w) := mul_smul ca cb (L z w)
        _ = ca • L z (cb • w) :=
          congrArg (fun v : (A.D 2).G m => ca • v) (map_smul (L z) cb w).symm
        _ = L (ca • z) (cb • w) :=
          (congrArg (fun l : (A.D 1).G m →ₗ[k] (A.D 2).G m => l (cb • w))
            (map_smul L ca z)).symm

def residual (m : ℕ) (x : (A.D 1).G m) : (A.D 2).G m :=
  let u : (A.D 2).G m := A.δ 0 m x
  let v : (A.D 2).G m := A.B 0 0 m x x
  u + (2:k)⁻¹ • v

theorem point_residual (x : A.Zero 0) :
    A.MC x ↔ ∀ m, A.residual m (A.inputScalar m ((x 0).val m)) = 0 := by
  rw [point_iff]
  let y := A.horizontal x 0 + (2:k)⁻¹ • A.term x 0 0
  have ht (m : ℕ) : A.outputScalar m (y.val m) =
      A.residual m (A.inputScalar m ((x 0).val m)) := by
    let z := (x 0).val m
    let u : (A.D 2).G m ⊗[k] Forms k 0 := (A.δ 0 m).rTensor (Forms k 0) ((piece k 0 0).subtype.lTensor ((A.D 1).G m) z)
    let v : (A.D 2).G m ⊗[k] Forms k 0 := binary 0 0 0 0 (A.B 0 0 m) z z
    change A.outputScalar m (u + (2:k)⁻¹ • v) = _
    rw [map_add,map_smul]
    exact congrArg₂ (fun d b : (A.D 2).G m => d + (2:k)⁻¹ • b) (A.unary_scalar z) (A.binary_scalar z z)
  change y = 0 ↔ _
  refine ⟨fun hy m => ?_,fun h => ?_⟩
  · rw [← ht,hy]
    exact map_zero _
  · apply Subtype.ext; funext m
    apply (A.outputScalar m).injective
    change A.outputScalar m (y.val m) = A.outputScalar m 0
    rw [ht,h m,map_zero]

def axis : A.Zero 0 ≃ (A.D 1).Limit k :=
  A.pointEquiv.trans ((A.D 1).changeEquiv (asScalar k))

theorem axis_at (x : A.Zero 0) (m : ℕ) :
    A.inputScalar m ((x 0).val m) = TensorProduct.rid k ((A.D 1).G m) ((A.axis x).val m) := by
  change A.inputScalar m ((x 0).val m) = TensorProduct.rid k ((A.D 1).G m)
    ((asScalar k).toLinearMap.lTensor ((A.D 1).G m) ((x 0).val m))
  generalize (x 0).val m = z
  induction z with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | tmul z a =>
    rw [inputScalar_at,LinearMap.lTensor_tmul,TensorProduct.rid_tmul]
    rfl

theorem residual_iff (x : A.Zero 0) :
    A.MC x ↔ ∀ m, A.residual m
      (TensorProduct.rid k ((A.D 1).G m) ((A.axis x).val m)) = 0 := by
  simp only [point_residual,axis_at]

#print axioms axis_at
#print axioms residual_iff
#print axioms unary_scalar
#print axioms binary_scalar
#print axioms point_residual
end Ops
end HigherReconstruction.HRForms
end
