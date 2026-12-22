import HigherReconstruction.DiagonalBRTVOriginalProjectiveStalk31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31

/-! Stable equality of genuine ordinary linear maps is respected by
the actual original coherent projection. The projective-zero condition
is discharged using the verified theorem on the same original Raw. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u w
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem originalProjection_stable_eq31 (S : Singularity k R)
    {M N P : Coh R} (hz : S.model.dg.ident (S.coh.atModule P) = 0)
    (f g : M.M →ₗ[R] N.M) (u : M.M →ₗ[R] P.M) (v : P.M →ₗ[R] N.M)
    (he : f-g = v.comp u) : S.coh.fromMap f = S.coh.fromMap g := by
  have hu : S.coh.fromMap (M:=M) (N:=P) u = 0 :=
    S.model.dg.hzero_to_identZero31 hz _
  have hzero : S.coh.fromMap (M:=M) (N:=N) (v.comp u) = 0 := by
    rw [S.coh.mul (M:=M) (N:=P) (T:=N) u v,hu]
    exact S.model.dg.comp_zero_rightH031 _
  have h := congrArg (S.coh.fromMap (M:=M) (N:=N)) he
  rw [map_sub,hzero] at h
  exact sub_eq_zero.mp h

namespace Source
variable {I : Type u} [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type w} [Fintype J] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}

theorem Raw.projection_stable_eq31 (U : Raw A e Z K) (nz : A.potential ≠ 0)
    {M N P : Coh R} (hP : Module.Projective R P.M)
    (f g : M.M →ₗ[R] N.M) (u : M.M →ₗ[R] P.M) (v : P.M →ₗ[R] N.M)
    (he : f-g = v.comp u) : U.singular.coh.fromMap f = U.singular.coh.fromMap g := by
  letI := hP
  exact originalProjection_stable_eq31 U.singular (U.projectiveStalk_ident_zero31 nz P)
    f g u v he
end Source

#print axioms originalProjection_stable_eq31
#print axioms Source.Raw.projection_stable_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
