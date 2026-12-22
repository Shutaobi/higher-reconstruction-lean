import HigherReconstruction.DiagonalBRTVVacuum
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

/-- PV (2.19): the map from the actual odd-to-even cokernel. -/
def augment : Fold.cok (point hb) →ₗ[P k I] (P k I ⧸ m k I) :=
  (LinearMap.range (Fold.d₁ (point hb))).liftQ (project hb) (by
    rintro _ ⟨x,rfl⟩
    exact project_d hb x)

theorem augment_mk (x : (point hb).obj.part 0) :
    augment hb ((LinearMap.range (Fold.d₁ (point hb))).mkQ x) =
      Ideal.Quotient.mk (m k I) ((aug x.val) 0) := rfl

def vacuumClass : Fold.cok (point hb) :=
  (LinearMap.range (Fold.d₁ (point hb))).mkQ ⟨(1 : Space k I),DiagonalExterior.one_mem⟩

theorem augment_one : augment hb (vacuumClass hb) = 1 := by
  rw [vacuumClass,augment_mk]
  change Ideal.Quotient.mk _ ((aug (1 : Space k I)) 0) = 1
  rw [map_one]
  change Ideal.Quotient.mk _ ((AddMonoidAlgebra.single (0:ℤ) (1 : P k I)) 0) = 1
  rw [AddMonoidAlgebra.single_apply,if_pos rfl,map_one]

theorem onto : Function.Surjective (augment hb) := by
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨x • vacuumClass hb,?_⟩
  rw [map_smul,augment_one,Algebra.smul_def,mul_one]
  rfl

#print axioms augment_mk
#print axioms augment_one
#print axioms onto
end PV
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
