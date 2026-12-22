import HigherReconstruction.HHBarCharResidual
import HigherReconstruction.KoszulExteriorCone

/-! Actual coordinate creation, contraction, and erasure on the whole
exterior algebra. Unbounded exterior expressions are handled by induction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Residual
open CompletedDiagonalOperators KoszulExteriorCone

variable {R T I : Type*} [CommRing R] [CommRing T] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

abbrev put (R : Type*) [CommRing R] (i : I) : Module.End R (Forms R I) :=
  wedge (Pi.single i 1 : I → R)
abbrev take (R : Type*) [CommRing R] (i : I) : Module.End R (Forms R I) :=
  contract (LinearMap.proj i)

theorem axes (P : Forms R I → Prop)
    (one : P 1)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ r : R, ∀ x, P x → P (r • x))
    (step : ∀ i x, P x → P (put R i x))
    (z : Forms R I) : P z := by
  have zero : P 0 := by simpa using smul 0 1 one
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul r _ one
  | add x y hx hy => exact add x y hx hy
  | ι_mul x v ih =>
    change P (wedge (R:=R) v x)
    have hv : (∑ i, v i • (Pi.single i 1 : I → R)) = v := by
      funext a
      rw [Finset.sum_apply,Finset.sum_eq_single a]
      · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      · intro i _ hi; rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hi),smul_zero]
      · simp
    rw [← hv]
    rw [map_sum,LinearMap.sum_apply]
    simp only [map_smul,LinearMap.smul_apply]
    generalize (Finset.univ : Finset I) = t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero
    | @insert i t h ih' =>
      rw [Finset.sum_insert h]
      exact add _ _ (smul _ _ (step i x ih)) ih'

def block (R : Type*) [CommRing R] (j : I) : Module.End R (Forms R I) :=
  1 - put R j * take R j

omit [Fintype I] in
theorem block_apply (j : I) (z : Forms R I) :
    block R j z = z - put R j (take R j z) := rfl

omit [Fintype I] in
theorem take_put (j i : I) (z : Forms R I) :
    take R j (put R i z) =
      (if i = j then z else 0) - put R i (take R j z) := by
  apply eq_sub_of_add_eq
  have c : take R j (put R i z) + put R i (take R j z) =
      (Pi.single i 1 : I → R) j • z :=
    DFunLike.congr_fun (basicCAR (R:=R) (V:=I → R) (LinearMap.proj j) (Pi.single i 1)) z
  rw [c]
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same,one_smul,if_pos rfl]
  · rw [Pi.single_eq_of_ne (Ne.symm h),zero_smul,if_neg h]

omit [Fintype I] in
theorem block_put (j i : I) (z : Forms R I) :
    block R j (put R i z) = if i = j then 0 else put R i (block R j z) := by
  rw [block_apply,take_put,map_sub,block_apply,map_sub]
  split_ifs with h
  · subst j
    have sq : put R i (put R i (take R i z)) = 0 :=
      DFunLike.congr_fun (wedge_sq (R:=R) (Pi.single i 1 : I → R)) (take R i z)
    rw [sq,sub_zero,sub_self]
  · have ac : put R i (put R j (take R j z)) + put R j (put R i (take R j z)) = 0 :=
      DFunLike.congr_fun (wedge_anticommutes (R:=R) (Pi.single i 1) (Pi.single j 1))
        (take R j z)
    rw [map_zero,zero_sub,← eq_neg_of_add_eq_zero_left ac]

def project (R : Type*) [CommRing R] : List I → Module.End R (Forms R I)
  | [] => 1
  | j::l => block R j * project R l

omit [Fintype I] in
theorem project_one (l : List I) : project R l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [project, Module.End.mul_apply,ih,block_apply]
    have h : take R j 1 = 0 := CliffordAlgebra.contractLeft_one 0 _
    rw [h,map_zero,sub_zero]

omit [Fintype I] in
theorem project_put (l : List I) (i : I) (z : Forms R I) :
    project R l (put R i z) = if i ∈ l then 0 else put R i (project R l z) := by
  induction l with
  | nil => rw [if_neg (List.not_mem_nil)]; rfl
  | cons j l ih =>
    rw [project,Module.End.mul_apply,Module.End.mul_apply,ih]
    by_cases h : i ∈ l
    · rw [if_pos h,map_zero,if_pos (List.mem_cons_of_mem _ h)]
    · rw [if_neg h,block_put]
      simp only [List.mem_cons, h, or_false]

omit [Fintype I] in
theorem project_fixed (l : List I) (z : Forms R I)
    (h : ∀ j ∈ l, take R j z = 0) : project R l z = z := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [project,Module.End.mul_apply,ih (fun i e => h i (List.mem_cons_of_mem _ e)),
       block_apply,h j List.mem_cons_self,map_zero,sub_zero]

#print axioms axes
#print axioms project_put
#print axioms project_fixed
end HigherReconstruction.Characteristic.Residual
