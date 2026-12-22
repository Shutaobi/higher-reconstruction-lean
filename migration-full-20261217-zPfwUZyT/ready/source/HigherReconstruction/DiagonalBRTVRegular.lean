import HigherReconstruction.DiagonalPolarUniformCut
import HigherReconstruction.FKNoeth
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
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


/-- A regular system of parameters exhibited in *any* ordering.
This is the criterion for a Noetherian local ring used here. The
successive multiplications are on the actual quotient rings. -/
structure Parameters (k : Type u) [Field k] (I : Type v) [Fintype I] : Prop where
  noetherian : IsNoetherianRing (P k I)
  generate : coordinateIdeal (R:=k) (Finset.univ : Finset I) =
    IsLocalRing.maximalIdeal (P k I)
  successive : ∀ (S : Finset I) (i : I), i ∉ S →
    Function.Injective (fun a : P k I ⧸ coordinateIdeal S =>
      Ideal.Quotient.mk (coordinateIdeal (R:=k) S) (X i) * a)

theorem coordinate_max (k : Type u) [Field k] (I : Type v) [Fintype I] [DecidableEq I] :
    coordinateIdeal (R:=k) (Finset.univ : Finset I) =
    IsLocalRing.maximalIdeal (P k I) := by
  rw [← coordinate_erase_kernel]
  ext f
  change erase Finset.univ f = 0 ↔ ¬ IsUnit f
  have a : mask (R:=k) (Finset.univ : Finset I) = 0 :=
    funext fun i => if_pos (Finset.mem_univ i)
  rw [erase,a,rescale_zero_apply,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
  constructor
  · intro e
    simpa only [constantCoeff_C,map_zero] using congrArg constantCoeff e
  · intro e; rw [e,map_zero]

omit [Fintype I] in
theorem coordinate_succ (S : Finset I) (i : I) (hi : i ∉ S)
    (f : P k I) (h : X i * f ∈ coordinateIdeal S) : f ∈ coordinateIdeal S := by
  rw [← coordinate_erase_kernel,RingHom.mem_ker] at h ⊢
  rw [map_mul,erase_X,if_neg hi] at h
  exact coordinate_regular _ _ h

theorem parameters (k : Type u) [Field k] (I : Type v) [Fintype I] [DecidableEq I] :
    Parameters k I := by
  refine ⟨FiniteQuotient.Recognition.Periodic.Series.finite_noetherian k I,
    coordinate_max k I,?_⟩
  intro S i hi a b eq
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  dsimp only at eq
  rw [← map_mul,← map_mul,Ideal.Quotient.eq,← mul_sub] at eq
  exact Ideal.Quotient.eq.mpr (coordinate_succ S i hi _ eq)

#print axioms coordinate_max
#print axioms coordinate_succ
#print axioms parameters

end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
