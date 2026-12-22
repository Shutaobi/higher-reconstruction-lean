import HigherReconstruction.DiagonalBRTVOriginalFreeRankProjection31
import Mathlib.Algebra.Module.Projective

/-!
A finite projective coherent module is an actual retract of a finite
free module, obtained by splitting the chosen finite surjection. This
proves vanishing in the same Raw singularity model and gives existence
of a primitive there. It does not identify shifts or classify arbitrary
bounded perfect complexes in the target.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cycles cls exacts)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
include nz

theorem Raw.projectiveStalk_ident_zero31 (M : Coh R) [Module.Projective R M.M] :
    U.singular.model.dg.ident (U.singular.coh.atModule M) = 0 := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R M.M
  obtain ⟨f,hf⟩ := Module.projective_lifting_property g (LinearMap.id : M.M →ₗ[R] M.M) hg
  exact Raw.retractOfFreeRankProjection_ident_zero31 R U nz n f g hf

theorem Raw.projectiveStalk_target_primitive_exists31 (M : Coh R) [Module.Projective R M.M] :
    ∃ h : (U.singular.model.dg.hom (U.singular.coh.atModule M)
        (U.singular.coh.atModule M)).X (-1),
      (U.singular.model.dg.hom (U.singular.coh.atModule M)
        (U.singular.coh.atModule M)).d (-1) h =
        U.singular.model.dg.id (U.singular.coh.atModule M) := by
  let T := U.singular.model.dg
  let M₀ := U.singular.coh.atModule M
  let D := T.hom M₀ M₀
  let z : cycles D 0 := ⟨T.id M₀,T.closed M₀⟩
  have hz : cls D 0 z = 0 := U.projectiveStalk_ident_zero31 nz M
  have he : z ∈ exacts D 0 := (Submodule.Quotient.mk_eq_zero (exacts D 0)).mp hz
  let w : D.X ((-1:ℤ)+1) := T.id M₀
  have hw : w ∈ DiagonalEnriched.boundaries D ((-1:ℤ)+1) := he
  exact (DiagonalEnriched.boundary_at (D:=D) (n:=(-1:ℤ)) w).mp hw

#print axioms Raw.projectiveStalk_ident_zero31
#print axioms Raw.projectiveStalk_target_primitive_exists31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
