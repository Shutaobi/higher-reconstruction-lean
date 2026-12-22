import HigherReconstruction.DiagonalNormalEven
import HigherReconstruction.ContactHKRExteriorContraction
import HigherReconstruction.DiagonalNormalChain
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

open HigherReconstruction.KoszulExteriorCone

def contraction (k : Type) [Field k] (i : I) :
    Exterior k I →ₗ[k] Exterior k I :=
  (ExteriorDiff.contract (R:=Periodic k) (LinearMap.proj i :
    (I → Periodic k) →ₗ[Periodic k] Periodic k)).restrictScalars k

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem contraction_scalar (i : I) (x : Periodic k) :
    contraction k i (algebraMap (Periodic k) _ x) = 0 :=
  ExteriorDiff.contract_scalar _ _

omit [Fintype I] [CharZero k] in
theorem contraction_letter (i j : I) :
    contraction k i (theta k j) = if i=j then 1 else 0 := by
  let f : (I → Periodic k) →ₗ[Periodic k] Periodic k := LinearMap.proj i
  change ExteriorDiff.contract f (ExteriorAlgebra.ι _ (Pi.single j 1)) = _
  rw [ExteriorDiff.contract_ι]
  change algebraMap (Periodic k) (Exterior k I) ((Pi.single j 1 : I → Periodic k) i) = _
  by_cases h : i=j
  · subst j;rw [Pi.single_eq_same,map_one,if_pos rfl]
  · rw [Pi.single_eq_of_ne h,map_zero,if_neg h]

def coord (k : Type) [Field k] (q : ℤ) : Periodic k →ₗ[k] k where
  toFun z := z q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trace (k I : Type) [Field k] (q : ℤ) : Exterior k I →ₗ[k] k :=
  (coord k q).comp ((aug (R:=Periodic k) (V:=I → Periodic k)).toLinearMap.restrictScalars k)

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem trace_scalar (p q : ℤ) :
    trace k I q (algebraMap (Periodic k) _ (period k p)) = if q=p then 1 else 0 := by
  change (aug (R:=Periodic k) (V:=I → Periodic k)
    (algebraMap (Periodic k) _ (period k p))) q = _
  rw [AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,period,
    AddMonoidAlgebra.single_apply]
  simp [eq_comm]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem trace_unit (q : ℤ) : trace k I q 1 = if q=0 then 1 else 0 := by
  have h := trace_scalar (k:=k) (I:=I) 0 q
  rwa [period,← AddMonoidAlgebra.one_def,map_one] at h

def rawAxis (k : Type) [Field k] : Option I → Exterior k I →ₗ[k] k
  | none => trace k I 1
  | some i => (trace k I 0).comp (contraction k i)

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem rawAxis_unit (c : Option I) : rawAxis k c 1 = 0 := by
  cases c with
  | none => simp [rawAxis,trace_unit]
  | some i =>
    have h := contraction_scalar i (1 : Periodic k)
    rw [map_one] at h
    rw [rawAxis,LinearMap.comp_apply,h,map_zero]

def toAug (f : A →ₗ[k] k) (h : f 1 = 0) : Aug k A →ₗ[k] k :=
  (scalars k A).liftQ f (by
    rw [scalars,Submodule.span_le]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact h)

omit [CharZero k] in
theorem toAug_norm (f : A →ₗ[k] k) (h : f 1 = 0) (a : A) :
    toAug f h (norm a) = f a := rfl

def readAxis (k : Type) [Field k] (c : Option I) :
    Aug k (Exterior k I) →ₗ[k] k :=
  toAug (rawAxis k c) (rawAxis_unit c)

omit [Fintype I] [CharZero k] in
theorem dual_axis (c d : Option I) : readAxis k c (norm (axis k d)) = if c=d then 1 else 0 := by
  rw [readAxis,toAug_norm]
  cases c <;> cases d
  · simp [axis,rawAxis,trace_scalar]
  · rename_i i
    change coord k 1 (aug (ExteriorAlgebra.ι (Periodic k) (Pi.single i 1))) = _
    rw [aug_ι,map_zero,if_neg (by simp)]
  · simp [axis,rawAxis,contraction_scalar]
  · rename_i i j
    rw [axis,rawAxis,LinearMap.comp_apply,contraction_letter]
    by_cases h : i=j
    · subst j; simp [trace_unit]
    · simp [h]

#print axioms contraction_letter
#print axioms dual_axis
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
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

theorem read_cell (m : Cell I n) (z : ModuleAt k I n) :
    extract (readAxis k) m (shuffle k I n z) = z m :=
  extract_compare _ _ dual_axis m z

theorem shuffle_injective (n : ℕ) : Function.Injective (shuffle k I n) :=
  injective _ _ dual_axis n

theorem derivative_square (x : ModuleAt k I (n+2)) :
    derivative k I n (derivative k I (n+1) x) = 0 := by
  apply shuffle_injective
  rw [← shuffle_d,← shuffle_d,d_square,map_zero]

theorem derivative_kernel (x : ModuleAt k I 1) : mult 0 (derivative k I 0 x) = 0 := by
  rw [← shuffle_augment,← shuffle_d,epsilon_delta]

theorem signed_actions {p : ℤ} {a : Exterior k I} (ha : a ∈ piece k I p)
    (b : Exterior k I) (z : ModuleAt k I (n+1)) :
    derivative k I n (actL (n+1) a (actR (n+1) b z)) =
      parity k p • actL n a (actR n b (derivative k I n z)) := by
  apply shuffle_injective
  rw [← shuffle_d,shuffle_actions,(evenBar k I).signed_left ha,d_right,shuffle_d,
    map_smul,shuffle_actions]

#print axioms shuffle_injective
#print axioms derivative_square
#print axioms derivative_kernel
#print axioms signed_actions
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
