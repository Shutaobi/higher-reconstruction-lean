import HigherReconstruction.DiagonalBRTVNormalization
import HigherReconstruction.DiagonalBRTVUnfold
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type v} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type a} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


namespace PV
open KoszulExteriorCone
variable {b : I → P k I} (hb : Splits F b)
omit [DecidableEq I]

abbrev m (k : Type u) [Field k] (I : Type v) := IsLocalRing.maximalIdeal (P k I)

/-- Exterior degree-zero projection at exponent zero.  On homogeneous
degree-zero vectors all other Laurent powers at the vacuum vanish. -/
def vacuum (k : Type u) [Field k] (I : Type v) : Space k I →ₗ[P k I] P k I where
  toFun x := (aug x) 0
  map_add' x y := by rw [map_add];rfl
  map_smul' a x := by
    change (aug (a • x)) 0 = a • (aug x) 0
    rw [← IsScalarTower.algebraMap_smul (Target k I) a x,map_smul,
      IsScalarTower.algebraMap_smul]
    rfl

omit [Fintype I] in
theorem vacuum_ι (x : Space k I) (b : I → Target k I) :
    vacuum k I (wedge b x) = 0 := by
  change (aug (wedge b x)) 0 = 0
  rw [wedge_apply,map_mul,aug_ι,zero_mul]
  rfl

theorem vacuum_d (b : I → P k I) (x : Space k I) :
    vacuum k I (DiagonalOrdinary.D b x) ∈ m k I := by
  rw [DiagonalOrdinary.D,factorization,LinearMap.add_apply,map_add,vacuum_ι,add_zero,rowAll,
    map_sum,LinearMap.sum_apply,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,LinearMap.smul_apply]
  change vacuum k I (algebraMap (P k I) (Target k I) (X i) • _) ∈ _
  rw [IsScalarTower.algebraMap_smul,map_smul,smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (by rw [m,Fibre.max_iff,constantCoeff_X])

def project : (point hb).obj.part 0 →ₗ[P k I] P k I ⧸ m k I :=
  (m k I).mkQ.comp ((vacuum k I).domRestrict _)

theorem project_d (x : (point hb).obj.part (-1)) :
    project hb (Fold.d₁ (point hb) x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (vacuum_d b x.val)

#print axioms vacuum_d
#print axioms project_d
end PV
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
