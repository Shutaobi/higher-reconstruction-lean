import HigherReconstruction.DiagonalBRTVDescend
import HigherReconstruction.DiagonalBRTVUnfold
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type u} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


/-- Affine coherent R-module. Its chosen image in the enhancement of
the singularity category will always have this *actual* source. -/
structure Coh (R : Type u) [CommRing R] where
  M : Type u
  [group : AddCommGroup M]
  [mod : Module R M]
  [finite : Module.Finite R M]

attribute [instance] Coh.group Coh.mod Coh.finite

def Coh.residue (R : Type u) [CommRing R] [IsLocalRing R] : Coh R where
  M := R ⧸ IsLocalRing.maximalIdeal R

namespace Fibre
omit [DecidableEq I] [Fintype I]
variable (s : Fibre k R F)

def cokernel (s : Fibre k R F) (V : Probe (P k I) (curvature F)) : Coh R where
  M := Fold.cok V
  mod := s.descend (Fold.killed V)
  finite := by
    letI := Fold.cok_finite V
    exact s.finite_descend (Fold.killed V)

theorem action_on_cokernel (V : Probe (P k I) (curvature F)) (x : Fold.cok V) (q : P k I) :
    s.π q • (show (s.cokernel V).M from x) = (show (s.cokernel V).M from q • x) :=
  s.descended (Fold.killed V) q x

variable [IsLocalRing R] (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)

def residueMap (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    P k I ⧸ IsLocalRing.maximalIdeal (P k I) →+* R ⧸ IsLocalRing.maximalIdeal R :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp s.π.toRingHom) (by
    intro x hx
    change Ideal.Quotient.mk _ (s.π x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,← s.residue_kernel h,RingHom.mem_ker,s.residue_eval]
    exact (max_iff x).mp hx)

theorem residueMap_bij : Function.Bijective (s.residueMap h) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk _ (s.π x) = 0 → Ideal.Quotient.mk _ x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,← s.residue_kernel h,RingHom.mem_ker,s.residue_eval,
      Ideal.Quotient.eq_zero_iff_mem,max_iff]
    exact id
  · intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y,rfl⟩ := s.onto x
    exact ⟨Ideal.Quotient.mk _ y,rfl⟩

#print axioms cokernel
#print axioms action_on_cokernel
#print axioms residueMap_bij
end Fibre
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
