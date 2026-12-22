import HigherReconstruction.DiagonalBRTVQuotient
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

theorem max_iff (f : P k I) :
    f ∈ IsLocalRing.maximalIdeal (P k I) ↔ constantCoeff f = 0 := by
  change ¬ IsUnit f ↔ _
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]

def lift0 (r : R) := constantCoeff (s.onto r).choose

include h in
theorem lift0_eval (f : P k I) : s.lift0 (s.π f) = constantCoeff f := by
  have z : (s.onto (s.π f)).choose - f ∈ Ideal.span {F} := by
    rw [← s.eq_zero,map_sub,(s.onto (s.π f)).choose_spec,sub_self]
  have a : Ideal.span {F} ≤ IsLocalRing.maximalIdeal (P k I) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) h)
  have e := (max_iff _).mp (a z)
  rw [map_sub,sub_eq_zero] at e
  exact e

def residue (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) : R →ₐ[k] k where
  toFun := s.lift0
  map_zero' := by simpa only [map_zero] using s.lift0_eval h 0
  map_one' := by simpa only [map_one] using s.lift0_eval h 1
  map_add' x y := by
    obtain ⟨x,rfl⟩ := s.onto x
    obtain ⟨y,rfl⟩ := s.onto y
    rw [← map_add,s.lift0_eval h,s.lift0_eval h,s.lift0_eval h,map_add]
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := s.onto x
    obtain ⟨y,rfl⟩ := s.onto y
    rw [← map_mul,s.lift0_eval h,s.lift0_eval h,s.lift0_eval h,map_mul]
  commutes' c := by
    rw [← s.π.commutes,s.lift0_eval h,MvPowerSeries.algebraMap_apply,constantCoeff_C]

theorem residue_eval (f : P k I) : s.residue h (s.π f) = constantCoeff f := s.lift0_eval h f

theorem isUnit (r : R) : IsUnit r ↔ s.residue h r ≠ 0 := by
  refine ⟨fun e => (e.map (s.residue h)).ne_zero,?_⟩
  obtain ⟨x,rfl⟩ := s.onto r
  rw [s.residue_eval h]
  exact fun e => (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr e)).map s.π

include s h in
theorem locality : IsLocalRing R := by
  letI : Nontrivial R := nontrivial_of_ne 0 1 (by
    intro e
    have a := congrArg (s.residue h) e
    rw [map_zero,map_one] at a
    exact zero_ne_one a)
  exact IsLocalRing.of_surjective' s.π.toRingHom s.onto

#print axioms lift0_eval
#print axioms isUnit
#print axioms locality

end Fibre
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
