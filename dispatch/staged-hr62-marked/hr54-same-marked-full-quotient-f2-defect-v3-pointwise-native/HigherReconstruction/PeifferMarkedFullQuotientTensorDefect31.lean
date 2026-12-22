import HigherReconstruction.PeifferMarkedFullQuotientCohProduct31

/-! The binary product defect of the verified unary representatives
maps the graded tensor of cohomology classes into actual boundaries. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap.DGSide
open scoped TensorProduct
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (c : (balanced W).Choice)

abbrev MarkedFullTensorPair31 (i j : ℤ) :=
  COS.H (full W) i ⊗[k] COS.H (full W) j

def markedFullBinaryDefect31 {i j l : ℤ} (e : i+j=l) :
    COS.H (full W) i →ₗ[k] COS.H (full W) j →ₗ[k] MarkedFullCycle31 W l := by
  let f : COS.H (full W) i →ₗ[k] COS.H (full W) j →ₗ[k] MarkedFullCycle31 W l :=
    (markedFullCycleProduct31 W e).compl₁₂ (markedFullUnary31 W c i)
      (markedFullUnary31 W c j)
  let g : COS.H (full W) i →ₗ[k] COS.H (full W) j →ₗ[k] MarkedFullCycle31 W l :=
    (markedFullCohProduct31 W c e).compr₂ (markedFullUnary31 W c l)
  refine LinearMap.mk₂ k (fun x y => f x y - g x y) ?_ ?_ ?_ ?_
  · intro x x' y
    rw [map_add f, map_add g, LinearMap.add_apply, LinearMap.add_apply]
    abel
  · intro a x y
    rw [map_smul f, map_smul g, LinearMap.smul_apply, LinearMap.smul_apply, smul_sub]
  · intro x y y'
    rw [map_add (f x), map_add (g x)]
    abel
  · intro a x y
    rw [map_smul (f x), map_smul (g x), smul_sub]

theorem markedFullBinaryDefect_classZero31 {i j l : ℤ} (e : i+j=l)
    (x : COS.H (full W) i) (y : COS.H (full W) j) :
    markedFullCycleClass31 W l (markedFullBinaryDefect31 W c e x y) = 0 := by
  change markedFullCycleClass31 W l
    (Periodic.product (A := full W) (markedFullUnary31 W c i x)
      (markedFullUnary31 W c j y) e -
       markedFullUnary31 W c l (markedFullCohProduct31 W c e x y)) = 0
  rw [map_sub, markedFullUnary_read31, ← markedFullCohProduct_apply31, sub_self]

theorem markedFullBinaryDefect_unitLeft31 (j : ℤ) (y : COS.H (full W) j) :
    markedFullBinaryDefect31 W c (zero_add j) (markedFullUnitClass31 W) y = 0 := by
  have he := markedFullCohProduct_unitLeft31 W c j y
  apply Subtype.ext
  change (markedFullUnary31 W c 0 (markedFullUnitClass31 W)).val *
        (markedFullUnary31 W c j y).val -
      (markedFullUnary31 W c j (markedFullCohProduct31 W c (zero_add j)
        (markedFullUnitClass31 W) y)).val = 0
  rw [he, markedFullUnitClass31, markedFullUnary_unit31,
    markedFullCoeffCycle_unitVal31, one_mul, sub_self]

theorem markedFullBinaryDefect_unitRight31 (i : ℤ) (x : COS.H (full W) i) :
    markedFullBinaryDefect31 W c (add_zero i) x (markedFullUnitClass31 W) = 0 := by
  have he := markedFullCohProduct_unitRight31 W c i x
  apply Subtype.ext
  change (markedFullUnary31 W c i x).val *
        (markedFullUnary31 W c 0 (markedFullUnitClass31 W)).val -
      (markedFullUnary31 W c i (markedFullCohProduct31 W c (add_zero i)
        x (markedFullUnitClass31 W))).val = 0
  rw [he, markedFullUnitClass31, markedFullUnary_unit31,
    markedFullCoeffCycle_unitVal31, mul_one, sub_self]

def markedFullDefectTensor31 {i j l : ℤ} (e : i+j=l) :
    MarkedFullTensorPair31 W i j →ₗ[k] MarkedFullCycle31 W l :=
  TensorProduct.lift (markedFullBinaryDefect31 W c e)

theorem markedFullDefectTensor_tmul31 {i j l : ℤ} (e : i+j=l)
    (x : COS.H (full W) i) (y : COS.H (full W) j) :
    markedFullDefectTensor31 W c e (x ⊗ₜ[k] y) =
      markedFullBinaryDefect31 W c e x y := by
  change TensorProduct.lift (markedFullBinaryDefect31 W c e) (x ⊗ₜ[k] y) = _
  exact TensorProduct.lift.tmul x y

def markedFullBoundaryDefectTensor31 {i j l : ℤ} (e : i+j=l) :
    MarkedFullTensorPair31 W i j →ₗ[k] ↥(At.boundaries (full W).W (full W).d l) :=
  (markedFullDefectTensor31 W c e).codRestrict _ (by
    intro t
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change markedFullCycleClass31 W l (markedFullDefectTensor31 W c e t) = 0
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp only [map_zero]
    · intro x y
      rw [markedFullDefectTensor_tmul31]
      exact markedFullBinaryDefect_classZero31 W c e x y
    · intro a b ha hb
      rw [map_add, map_add, ha, hb, add_zero])

theorem markedFullBoundaryDefectTensor_tmul31 {i j l : ℤ} (e : i+j=l)
    (x : COS.H (full W) i) (y : COS.H (full W) j) :
    (markedFullBoundaryDefectTensor31 W c e (x ⊗ₜ[k] y)).val =
      markedFullBinaryDefect31 W c e x y :=
  markedFullDefectTensor_tmul31 W c e x y

#print axioms markedFullBinaryDefect_classZero31
#print axioms markedFullBinaryDefect_unitLeft31
#print axioms markedFullBinaryDefect_unitRight31
#print axioms markedFullBoundaryDefectTensor_tmul31
end HigherReconstruction.PeifferBar.Adjoined
