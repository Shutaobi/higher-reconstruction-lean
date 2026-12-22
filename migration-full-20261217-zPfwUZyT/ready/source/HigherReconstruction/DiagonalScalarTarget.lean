import HigherReconstruction.DiagonalRatioRegular
import HigherReconstruction.DiagonalRightPost

/-!
# Scalar target of the diagonal augmentation

Give the genuine target P[u±] its S-action through s↦1 and z↦y.
The degree slices are cut out by the original exponent of u. There is
no additional relation on u.
-/

namespace HigherReconstruction.DiagonalScalar
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization CompletedDiagonalRegularity
open DiagonalWeights DiagonalRegularCAR DiagonalCurved DiagonalRect DiagonalExterior
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]

scoped instance overS : Module (S k I) (Target k I) :=
  Module.compHom _ (specialize (k := k) (I := I))

scoped instance overBase : Module (Coeff k I) (Target k I) :=
  Module.compHom _ ((specialize (k := k) (I := I)).comp put)

theorem smul_S (x : S k I) (t : Target k I) : x • t = specialize x * t := rfl
theorem smul_Base (x : Coeff k I) (t : Target k I) : x • t = specialize (put x) * t := rfl

scoped instance overTower : IsScalarTower (Coeff k I) (S k I) (Target k I) where
  smul_assoc a x y := by
    rw [smul_S,smul_S,smul_Base,Algebra.smul_def,map_mul,mul_assoc]

def spec (k I : Type*) [Field k] [Fintype I] : S k I →ₗ[S k I] Target k I where
  toFun := specialize
  map_add' := map_add _
  map_smul' a b := map_mul specialize a b

theorem spec_degree (n : ℤ) (x : S k I) (h : Mono n x) : Mono n (spec k I x) := by
  intro q hq
  change specialize x q = 0
  rw [specialize,AddMonoidAlgebra.mapRangeRingHom_apply,h q hq,map_zero]

theorem lift_degree (n : ℤ) (x : Target k I) (h : Mono n x) : Mono n (sectionMap x) := by
  intro q hq
  rw [sectionMap,AddMonoidAlgebra.mapRangeRingHom_apply,h q hq,map_zero]

def monoSpace (k I : Type*) [Field k] [Fintype I] (n : ℤ) :
    Submodule (Coeff k I) (Target k I) where
  carrier := {x | Mono n x}
  zero_mem' := Mono.zero n
  add_mem' := by intro x y hx hy; exact Mono.add hx hy
  smul_mem' a x hx := by
    change Mono n (a • x)
    rw [smul_Base,specialize_put]
    exact (show 0+n=n from zero_add _ ) ▸ (Mono.single (baseSpec a) 0 (show 2*0=0 by decide)).mul hx

variable [CharZero k]

theorem spec_coeff {x : S k I} (hx : spec k I x = 0) (q : ℤ) :
    x q ∈ ideal baseAxis (Finset.univ : Finset (Option I)) := by
  rw [ideal,Finset.coe_univ,Set.image_univ]
  change x q ∈ baseIdeal
  rw [← baseSpec_kernel,RingHom.mem_ker]
  have h := congrArg (fun t : Target k I => t q) hx
  change specialize x q = 0 at h
  rwa [specialize,AddMonoidAlgebra.mapRangeRingHom_apply] at h

theorem curvature_zero (F : MvPowerSeries I (Periodic k)) :
    specialize (period * put (difference F)) = 0 := by
  rw [map_mul,← dot_b,aDot,KoszulHessian.row_apply,map_sum]
  rw [Finset.sum_eq_zero (fun i _ => by rw [map_mul,specialize_axis,zero_mul]),mul_zero]

def scalarTarget (F : MvPowerSeries I (Periodic k)) :
    Object (Coeff k I) (S k I) (Target k I) (period * put (difference F)) where
  part := monoSpace k I
  D := 0
  homogeneous _ _ _ := Submodule.zero_mem _
  square x := by
    rw [smul_S,curvature_zero,zero_mul]
    rfl

#print axioms overTower
#print axioms spec_coeff
#print axioms scalarTarget
end
end HigherReconstruction.DiagonalScalar
