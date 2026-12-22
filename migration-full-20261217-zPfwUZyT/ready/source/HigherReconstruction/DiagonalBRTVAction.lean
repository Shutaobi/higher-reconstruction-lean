import HigherReconstruction.DiagonalBRTVNormalization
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

def act (s : Fibre k R F) (r : R) (x : U) := (s.onto r).choose • x

include aU in
theorem act_eq (q : P k I) (x : U) : s.act (s.π q) x = q • x := by
  have hq : (s.onto (s.π q)).choose - q ∈ Ideal.span {F} := by
    rw [← s.eq_zero,map_sub,(s.onto _).choose_spec,sub_self]
  obtain ⟨y,e⟩ := Ideal.mem_span_singleton.mp hq
  unfold act
  rw [← sub_eq_zero,← sub_smul,e,mul_comm,mul_smul,aU,smul_zero]

/-- A finite module over P killed by F as a module over the actual
R, via the prescribed P → R, not a new ring identified only abstractly. -/
def descend (s : Fibre k R F) (aU : ∀ x : U, F • x = 0) : Module R U where
  smul := s.act
  one_smul x := by
    change s.act 1 x = x
    rw [← map_one s.π,s.act_eq aU,one_smul]
  mul_smul r t x := by
    obtain ⟨q,rfl⟩ := s.onto r
    obtain ⟨z,rfl⟩ := s.onto t
    change s.act (s.π q * s.π z) x = s.act (s.π q) (s.act (s.π z) x)
    rw [← map_mul,s.act_eq aU,s.act_eq aU,s.act_eq aU,mul_smul]
  smul_zero r := smul_zero ((s.onto r).choose)
  smul_add r x y := smul_add ((s.onto r).choose) x y
  zero_smul x := by
    change s.act 0 x = 0
    rw [← map_zero s.π,s.act_eq aU,zero_smul]
  add_smul r t x := by
    obtain ⟨q,rfl⟩ := s.onto r
    obtain ⟨z,rfl⟩ := s.onto t
    change s.act (s.π q + s.π z) x = s.act (s.π q) x + s.act (s.π z) x
    rw [← map_add,s.act_eq aU,s.act_eq aU,s.act_eq aU,add_smul]

include aU in
theorem descended (q : P k I) (x : U) :
    letI := s.descend aU
    s.π q • x = q • x := s.act_eq aU q x

#print axioms act_eq
#print axioms descend
#print axioms descended
end Fibre
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
