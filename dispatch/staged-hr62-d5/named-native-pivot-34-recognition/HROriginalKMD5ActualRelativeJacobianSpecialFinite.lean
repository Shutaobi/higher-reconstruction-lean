import HROriginalKMD5ActualRelativeJacobianDiskFinite
import Mathlib.RingTheory.PowerSeries.Basic

/-! The special fibre of the original relative Jacobian scheme is a
finite K-module. Its usual K-action is identified with the O-action
reduced by t using the literal parameter and constant coefficient.
This is not a claim about the separate exceptional resolution fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular HROriginalKMGenericGeometry
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def actualD5RelativeJacobianSpecialIdeal : Ideal (OriginalD5RelativeJacobianRing c) := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  exact Ideal.span {algebraMap (Base K) (OriginalD5RelativeJacobianRing c) PowerSeries.X}

abbrev OriginalD5RelativeJacobianSpecial := OriginalD5RelativeJacobianRing c ⧸ actualD5RelativeJacobianSpecialIdeal c

def actualD5RelativeJacobianSpecialDiskRead :
    Base K →+* OriginalD5RelativeJacobianSpecial c := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  exact (Ideal.Quotient.mk (actualD5RelativeJacobianSpecialIdeal c)).comp
    (algebraMap (Base K) (OriginalD5RelativeJacobianRing c))

def actualD5RelativeJacobianSpecialGroundAlgebra :
    Algebra K (OriginalD5RelativeJacobianSpecial c) :=
  ((actualD5RelativeJacobianSpecialDiskRead c).comp PowerSeries.C).toAlgebra

theorem actualD5RelativeJacobianSpecialDiskRead_t :
    actualD5RelativeJacobianSpecialDiskRead c PowerSeries.X = 0 := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

theorem actualD5RelativeJacobianSpecialDiskRead_reduce (a : Base K) :
    actualD5RelativeJacobianSpecialDiskRead c a =
      actualD5RelativeJacobianSpecialDiskRead c (PowerSeries.C (PowerSeries.constantCoeff a)) := by
  have h : PowerSeries.constantCoeff (a - PowerSeries.C (PowerSeries.constantCoeff a)) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨b, hb⟩ := PowerSeries.X_dvd_iff.mpr h
  apply sub_eq_zero.mp
  rw [← map_sub, hb, map_mul, actualD5RelativeJacobianSpecialDiskRead_t, zero_mul]

theorem actualD5RelativeJacobian_special_finite_over_ground
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (finiteNil : FiniteOfFinitelyGeneratedNilKernel.{u}) :
    letI := actualD5RelativeJacobianSpecialGroundAlgebra c
    Module.Finite K (OriginalD5RelativeJacobianSpecial c) := by
  letI := actualD5RelativeJacobianDiskAlgebra c
  letI := actualD5RelativeJacobianSpecialGroundAlgebra c
  letI : Algebra (Base K) K := (PowerSeries.constantCoeff : Base K →+* K).toAlgebra
  letI : IsScalarTower (Base K) K (OriginalD5RelativeJacobianSpecial c) :=
    IsScalarTower.of_algebraMap_eq (actualD5RelativeJacobianSpecialDiskRead_reduce c)
  letI : Module.Finite (Base K) (OriginalD5RelativeJacobianRing c) :=
    actualD5RelativeJacobian_finite_over_originalDisk c disk finiteNil
  letI : Module.Finite (Base K) (OriginalD5RelativeJacobianSpecial c) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ (Base K) (actualD5RelativeJacobianSpecialIdeal c)).toLinearMap
    (Ideal.Quotient.mkₐ_surjective (Base K) (actualD5RelativeJacobianSpecialIdeal c))
  exact Module.Finite.of_restrictScalars_finite (Base K) K (OriginalD5RelativeJacobianSpecial c)

#print axioms actualD5RelativeJacobianSpecialDiskRead_t
#print axioms actualD5RelativeJacobianSpecialDiskRead_reduce
#print axioms actualD5RelativeJacobian_special_finite_over_ground
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
