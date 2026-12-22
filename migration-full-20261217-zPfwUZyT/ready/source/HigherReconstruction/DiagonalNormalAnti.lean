import HigherReconstruction.DiagonalNormalHom
import HigherReconstruction.DiagonalNormalFaithfulness
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian
namespace Small
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open HigherReconstruction.Characteristic 
open HigherReconstruction.DiagonalWeights

omit [Fintype I] [CharZero k] in
theorem anti_of (σ : A →ₐ[k] A) (v : Option I → A) (i : I) (H : A →ₗ[k] A)
    (flip : ∀ x, H (σ x) = -σ (H x))
    (prod : ∀ x y, H (σ x * y) = x * H y + H (σ x) * y)
    (readV : ∀ c, H (v c) = if c=some i then 1 else 0) :
    Anti σ v i (H.rTensor A) := by
  intro c t z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.rTensor_tmul,coeff_apply,coeff_apply,map_sub,map_smul,
      LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,prod,flip,readV,neg_mul,
      TensorProduct.add_tmul,TensorProduct.neg_tmul,TensorProduct.neg_tmul,smul_neg]
    by_cases e : c = some i
    · rw [if_pos e,mul_one,if_pos e];abel
    · rw [if_neg e,mul_zero,TensorProduct.zero_tmul,if_neg e];abel
  | add a b ha hb =>
    rw [map_add,map_add,map_add,map_add,add_add_add_comm,ha,hb]
    split <;> simp

theorem sign_scalar (u : Periodic k) :
    (evenBar k I).sign (algebraMap (Periodic k) _ u) =
      algebraMap (Periodic k) _ u := by
  refine AddMonoidAlgebra.induction_linear (p:=fun r =>
      (evenBar k I).sign (algebraMap (Periodic k) _ r) =
        algebraMap (Periodic k) _ r) u ?_ ?_ ?_
  · simp
  · intro x y hx hy;rw [map_add,map_add,hx,hy]
  · intro d a
    have h : algebraMap (Periodic k) (Exterior k I) (AddMonoidAlgebra.single d a) ∈
        (evenBar k I).G (2*d) := piece_laurent (Mono.single a d rfl)
    rw [Pieces.sign_at _ h,parity, (show Even (2*d) from ⟨d,by omega⟩).neg_one_zpow,one_smul]

theorem sign_letter (i : I) :
    (evenBar k I).sign (theta k i) = -theta k i := by
  rw [Pieces.sign_at _ (show theta k i ∈ (evenBar k I).G 1 from theta_one i)]
  simp [parity]

theorem sign_ext (x : Exterior k I) :
    (evenBar k I).sign x = CliffordAlgebra.involute x := by
  refine Residual.axes (R:=Periodic k) (I:=I)
    (fun z => (evenBar k I).sign z = CliffordAlgebra.involute z) ?_ ?_ ?_ ?_ x
  · dsimp only; rw [map_one,map_one]
  · intro u v h g;rw [map_add,map_add,h,g]
  · intro a u h;rw [Algebra.smul_def,map_mul,sign_scalar,h,map_mul,AlgHom.commutes]
  · intro i u h
    change (evenBar k I).sign (theta k i*u) = CliffordAlgebra.involute (theta k i*u)
    rw [map_mul,sign_letter,h,map_mul]
    unfold theta
    rw [CliffordAlgebra.involute_ι]

omit [Fintype I] [CharZero k] [DecidableEq I] in
theorem contract_flip {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] 
    (f : V →ₗ[R] R) (x : ExteriorAlgebra R V) :
    ExteriorDiff.contract f (CliffordAlgebra.involute x) =
      -CliffordAlgebra.involute (ExteriorDiff.contract f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes,ExteriorDiff.contract_scalar,map_zero,neg_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,neg_add]
  | ι_mul x y h =>
    rw [map_mul,CliffordAlgebra.involute_ι,neg_mul,map_neg,ExteriorDiff.contract_mul,
      ExteriorDiff.contract_mul,h,map_add,map_mul,map_mul,CliffordAlgebra.involute_involute,
      ExteriorDiff.contract_ι,AlgHom.commutes,CliffordAlgebra.involute_ι,neg_mul,mul_neg,neg_neg]

theorem actual_anti (i : I) :
    Anti (evenBar k I).sign (axis k) i ((contraction k i).rTensor _) := by
  refine anti_of _ _ i _ ?_ ?_ ?_
  · intro x
    rw [sign_ext,sign_ext]
    exact contract_flip (LinearMap.proj i : (I→Periodic k) →ₗ[Periodic k] Periodic k) x
  · intro x y
    rw [sign_ext]
    change ExteriorDiff.contract (LinearMap.proj i : (I→Periodic k) →ₗ[Periodic k] Periodic k)
      (CliffordAlgebra.involute x * y) = _
    rw [ExteriorDiff.contract_mul,CliffordAlgebra.involute_involute]
    rfl
  · intro c
    cases c with
    | none => exact contraction_scalar i (period k 1)
    | some j =>
      change contraction k i (theta k j) = _
      simp only [contraction_letter,Option.some.injEq,eq_comm]

#print axioms anti_of
#print axioms sign_ext
#print axioms actual_anti
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
