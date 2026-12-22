import HigherReconstruction.HRFormsMixed
import HigherReconstruction.HRFormsBinary

/-! A temporary ambient target for a cut calculation. The *labelled*
degrees still determine every Koszul sign, but the forms may be read
in the whole coefficient algebra. This lets us feed the curvature
tensor straight into the first Taylor slot. It is not a change of the
coefficient algebra or of the quotient. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {r n : ℕ}
variable {V : Fin r → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {A B C : Type} [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
set_option maxHeartbeats 540000

def rawSigned (p e : Fin r → ℤ) (F : MultilinearMap k V B) (n : ℕ) :
    MultilinearMap k (InterSlots k V (fun _ => Forms k n)) (B ⊗[k] Forms k n) :=
  χ k (crossing p e) •
  (TensorProduct.map (PiTensorProduct.lift F)
    (PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin k r (Forms k n)))).compMultilinearMap
    (regroup k V (fun _ => Forms k n))

theorem rawSigned_pure (p e : Fin r → ℤ) (F : MultilinearMap k V B)
    (x : ∀ i, V i) (a : Fin r → Forms k n) :
    rawSigned p e F n (fun i => x i ⊗ₜ[k] a i) = atom p e (F x) a := by
  rw [rawSigned,MultilinearMap.smul_apply,LinearMap.compMultilinearMap_apply,
    regroup_pure,TensorProduct.map_tmul,PiTensorProduct.lift.tprod,
    PiTensorProduct.lift.tprod,MultilinearMap.mkPiAlgebraFin_apply]
  rfl

theorem rawSigned_restrict (p e : Fin r → ℤ) (F : MultilinearMap k V B)
    (x : ∀ i, Mixed k V e n i) :
    rawSigned p e F n (fun i => (piece k n (e i)).subtype.lTensor (V i) (x i)) =
      signed p e F n x := by
  have h : (rawSigned p e F n).compLinearMap
      (fun i => (piece k n (e i)).subtype.lTensor (V i)) = signed p e F n := by
    apply extSlots
    intro u a
    simp only [MultilinearMap.compLinearMap_apply,LinearMap.lTensor_tmul,
      rawSigned_pure,signed_pure]
    rfl
  exact DFunLike.congr_fun h x

def rawBinary (n : ℕ) (q e : ℤ) (F : A →ₗ[k] B →ₗ[k] C) :
    (A ⊗[k] Forms k n) →ₗ[k] (B ⊗[k] Forms k n) →ₗ[k] C ⊗[k] Forms k n :=
  χ k (e*q) • TensorProduct.lift
    ((TensorProduct.mapBilinear k B (Forms k n) C (Forms k n)).compl₁₂ F
      (LinearMap.mul k (Forms k n)))

theorem rawBinary_pure (q e : ℤ) (F : A →ₗ[k] B →ₗ[k] C) (x : A) (y : B)
    (a b : Forms k n) :
    rawBinary n q e F (x ⊗ₜ[k] a) (y ⊗ₜ[k] b) =
      χ k (e*q) • (F x y ⊗ₜ[k] (a*b)) := by
  rw [rawBinary,LinearMap.smul_apply,LinearMap.smul_apply,TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply,TensorProduct.mapBilinear_apply,TensorProduct.map_tmul]
  rfl

theorem rawBinary_restrict (q e f : ℤ) (F : A →ₗ[k] B →ₗ[k] C)
    (x : A ⊗[k] ↥(piece k n e)) (y : B ⊗[k] ↥(piece k n f)) :
    rawBinary n q e F ((piece k n e).subtype.lTensor A x)
      ((piece k n f).subtype.lTensor B y) = binary n q e f F x y := by
  induction x with
  | zero => simp
  | add _ _ h t => simp only [map_add,LinearMap.add_apply,h,t]
  | tmul v a =>
    induction y with
    | zero => simp
    | add _ _ h t => simp only [map_add,h,t]
    | tmul w b =>
      rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,rawBinary_pure,binary_pure]
      rfl

#print axioms rawSigned_pure
#print axioms rawSigned_restrict
#print axioms rawBinary_pure
#print axioms rawBinary_restrict
end HigherReconstruction.HRForms
end
