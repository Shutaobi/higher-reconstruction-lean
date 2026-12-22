import HigherReconstruction.DiagonalBRTVResidue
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

variable [IsLocalRing R]

theorem residue_kernel : RingHom.ker (s.residue h) = IsLocalRing.maximalIdeal R := by
  ext r
  change s.residue h r = 0 ↔ ¬ IsUnit r
  rw [s.isUnit h,not_not]

include s h in
theorem quotient_onto :
    Function.Surjective (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R)) := by
  intro z
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨s.residue h r,?_⟩
  change Ideal.Quotient.mk _ (algebraMap k R (s.residue h r)) = Ideal.Quotient.mk _ r
  rw [Ideal.Quotient.eq,← s.residue_kernel h,RingHom.mem_ker,map_sub,AlgHom.commutes]
  exact sub_self _

include s h in
theorem residue_finite : FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R) :=
  Module.Finite.of_surjective (Algebra.linearMap k (R ⧸ IsLocalRing.maximalIdeal R))
    (s.quotient_onto h)

/-- The comparison identifies the residue module using the indicated
augmentation, not just the cardinality of the residue field. -/
def residueIso (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ IsLocalRing.maximalIdeal R))
    ⟨(algebraMap k _).injective,s.quotient_onto h⟩).symm

theorem residueIso_mk (r : R) :
    s.residueIso h (Ideal.Quotient.mk _ r) = s.residue h r := by
  apply (s.residueIso h).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  change Ideal.Quotient.mk _ r = Ideal.Quotient.mk _ (algebraMap k R (s.residue h r))
  rw [Ideal.Quotient.eq,← s.residue_kernel h,RingHom.mem_ker,map_sub,AlgHom.commutes]
  exact sub_self _

theorem residueIso_coordinate (x : P k I) :
    s.residueIso h (Ideal.Quotient.mk _ (s.π x)) = constantCoeff x := by
  rw [s.residueIso_mk h,s.residue_eval h]

#print axioms residue_kernel
#print axioms residue_finite
#print axioms residueIso_coordinate

end Fibre
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
