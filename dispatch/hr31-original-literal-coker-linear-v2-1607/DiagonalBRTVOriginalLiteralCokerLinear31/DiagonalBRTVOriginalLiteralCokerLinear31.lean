import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerFunctor31
import HigherReconstruction.DiagonalBRTVLiteralCokerScalar31

/-! The actual literal H⁰ cokernel functor on the original S is
k-linear on each Hom space. This is a Hom map, not an independent
assertion that the chosen Orlov route has been normalized. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls exacts)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

include nz in
theorem literalCokerHZero_smul31 {Q T : Z2.Label A.normalized.potential} (a : k)
    (x : (ordinary A.normalized.potential).model.dg.Hom Q T 0) :
    literalCokerHZero31 U (a • x) = a • literalCokerHZero31 U x := by
  obtain ⟨f,rfl⟩ := (exacts ((ordinary A.normalized.potential).model.dg.hom Q T) 0).mkQ_surjective x
  rw [← map_smul (cls ((ordinary A.normalized.potential).model.dg.hom Q T) 0) a f]
  rw [literalCokerHZero_cls31 U nz,literalCokerHZero_cls31 U nz]
  let s := Source.presentation A e
  have h := s.onLiteralClosedCoker_smul31 (Q:=Q) (T:=T) a f
  exact (congrArg (U.singular.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)) h).trans
    (U.singular.coh.scalar (M:=s.entryCok Q.down) (N:=s.entryCok T.down) a
      (s.onLiteralClosedCoker31 f))

set_option synthInstance.maxHeartbeats 160000 in
def literalCokerHZeroLinear31 (U : Raw A e Z K) (nz : A.potential ≠ 0)
    (Q T : Z2.Label A.normalized.potential) :
    (ordinary A.normalized.potential).model.dg.Hom Q T 0 →ₗ[k]
      U.singular.model.dg.Hom
        (U.singular.coh.atModule ((Source.presentation A e).entryCok Q.down))
        (U.singular.coh.atModule ((Source.presentation A e).entryCok T.down)) 0 where
  toFun := literalCokerHZero31 U
  map_add' := literalCokerHZero_add31 U nz
  map_smul' := literalCokerHZero_smul31 U nz

#print axioms literalCokerHZero_smul31
#print axioms literalCokerHZeroLinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
