import HigherReconstruction.DiagonalBRTVAction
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


namespace Fibre
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
omit [Fintype I] [DecidableEq I]

variable {U V : Type (max u v)} [AddCommGroup U] [Module (P k I) U] [AddCommGroup V]
    [Module (P k I) V] (aU : ∀ x : U, F • x = 0) (aV : ∀ x : V, F • x = 0)

include aU in
theorem finite_descend [Module.Finite (P k I) U] :
    letI := s.descend aU
    Module.Finite R U := by
  letI := s.descend aU
  letI := s.π.toRingHom.toAlgebra
  letI : IsScalarTower (P k I) R U := IsScalarTower.of_algebraMap_smul
    (fun q x => s.act_eq aU q x)
  exact Module.Finite.of_restrictScalars_finite (P k I) R U

def descendMap (s : Fibre k R F) (aU : ∀ x : U, F • x = 0)
    (aV : ∀ x : V, F • x = 0) (f : U →ₗ[P k I] V) :
    letI := s.descend aU
    letI := s.descend aV
    U →ₗ[R] V := by
  letI := s.descend aU
  letI := s.descend aV
  refine ⟨f.toAddMonoidHom,?_⟩
  intro r x
  obtain ⟨q,rfl⟩ := s.onto r
  change f (s.act (s.π q) x) = s.act (s.π q) (f x)
  rw [s.act_eq aU,s.act_eq aV,map_smul]

#print axioms finite_descend
#print axioms descendMap
end Fibre
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
