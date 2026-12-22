import HigherReconstruction.OddRoofDRTargetAction

/-! The literal target unary differential on all graded tensors: each
marked slot is differentiated, with the sign of the preceding degrees.
This does not by itself assert the full unary-plus-binary coderivation law. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetUnary
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open TargetAction
open scoped TensorProduct DirectSum Classical
variable {k : Type} [Field k] {m : ℕ}
  (G : ℤ → Type) [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)]
  (δ : ∀ p, G p →ₗ[k] G (p+1))

def sign (k : Type) [Field k] (d : Fin m → ℤ) (i : Fin m) : k :=
  Weight.χ k (∑ j ∈ univ with j < i, d j)

def atLetter (d : Fin m → ℤ) (i j : Fin m) : G (d j) →ₗ[k] Graded G :=
  if j=i then (letter (k:=k) G (d j+1)).comp (δ (d j))
  else letter (k:=k) G (d j)

def homogeneous (d : Fin m → ℤ) :
    (⨂[k] i, G (d i)) →ₗ[k] Tensor (k:=k) G m :=
  ∑ i : Fin m, sign k d i • PiTensorProduct.map (atLetter G δ d i)

def unary : Tensor (k:=k) G m →ₗ[k] Tensor (k:=k) G m :=
  PiTensorProduct.lift (Mixed.glue (fun d =>
    (homogeneous G δ d).compMultilinearMap (PiTensorProduct.tprod k)))

theorem at_pure (d : Fin m → ℤ) (x : ∀ i, G (d i)) :
    unary G δ (TargetAction.pure G d x) =
      ∑ i : Fin m, sign k d i • PiTensorProduct.tprod k
        (fun j => if j=i then letter (k:=k) G (d j+1) (δ (d j) (x j))
          else letter (k:=k) G (d j) (x j)) := by
  rw [unary,TargetAction.pure,PiTensorProduct.lift.tprod]
  have h := Mixed.glue_at (k:=k) (B:=fun _ : Fin m => ℤ) (M:=fun _ d => G d)
    (Z:=Tensor (k:=k) G m)
    (fun d => (homogeneous G δ d).compMultilinearMap (PiTensorProduct.tprod k)) d x
  change (Mixed.glue (fun d => (homogeneous G δ d).compMultilinearMap (PiTensorProduct.tprod k)))
      (fun i => DirectSum.lof k ℤ G (d i) (x i)) = _
  rw [h]
  simp only [LinearMap.compMultilinearMap_apply,homogeneous,LinearMap.sum_apply,
    LinearMap.smul_apply,PiTensorProduct.map_tprod]
  apply sum_congr rfl
  intro i _
  apply congrArg (fun v => sign k d i • v)
  apply congrArg (PiTensorProduct.tprod k)
  funext j
  by_cases him : j=i <;> simp [atLetter,him]

section ExactTarget
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k] (P : Palette k I) (W : ℕ)

def targetD (d : ℤ) : Degree P W d →ₗ[k] Degree P W (d+1) :=
  subD P .even (W:ℤ) 1 (d+1)

theorem targetD_square (d : ℤ) : (targetD P W (d+1)).comp (targetD P W d) = 0 :=
  subD_square P .even (W:ℤ) 1 (d+1)

def targetUnary (m : ℕ) : OutTensor (k:=k) P W m →ₗ[k] OutTensor (k:=k) P W m :=
  unary (Degree P W) (targetD P W)

theorem target_at_pure (d : Fin m → ℤ) (x : ∀ i, Degree P W (d i)) :
    targetUnary P W m (TargetAction.pure (Degree P W) d x) =
      ∑ i : Fin m, sign k d i • PiTensorProduct.tprod k
        (fun j => if j=i then letter (k:=k) (Degree P W) (d j+1) (targetD P W (d j) (x j))
          else letter (k:=k) (Degree P W) (d j) (x j)) :=
  at_pure (Degree P W) (targetD P W) d x

end ExactTarget

#print axioms at_pure
#print axioms targetD_square
#print axioms target_at_pure
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetUnary
