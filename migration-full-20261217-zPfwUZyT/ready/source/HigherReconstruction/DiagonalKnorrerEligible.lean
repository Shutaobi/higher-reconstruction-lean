import HigherReconstruction.DiagonalKnorrerCommon
import HigherReconstruction.DiagonalKnorrerPerfect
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


namespace Hyperbolic
open PointRecovery.Morita.Z2

omit [DecidableEq I] in
/-- Check both finiteness conditions needed to apply the enhanced
Yoneda arrows. They are proved on the finite free model, not
predicates included in Knörrer or in the BRTV comparison. -/
theorem ordinary_ready (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    (ordinary F).model.dg.Pretriangulated ∧ Table.Karoubi.closed (ordinary F).model.dg := by
  have h : Table.Karoubi.closed (free F).dg :=
    Projector.closed (algebraMap k (P k I))
      ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) sq))
  let r := (ordinary F).raw h
  exact ⟨r.pre.mp (Slice.pre _ _),r.karoubi.mp h⟩

variable {s : Fibre k R F} {S : Singularity k R}
    (h : F ≠ 0) (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (V : Orlov s S (ordinary F))
include h sq V

theorem singular_ready : S.model.dg.Pretriangulated ∧ Table.Karoubi.closed S.model.dg :=
  ⟨(V.forward (affine h)).pre.mpr (ordinary_ready sq).1,
    (V.forward (affine h)).karoubi.mpr (ordinary_ready sq).2⟩

theorem supported_ready [IsLocalRing R] :
    S.supported.dg.Pretriangulated ∧ Table.Karoubi.closed S.supported.dg :=
  ⟨Table.Hull.pre S.residue (singular_ready h sq V).1,
    Table.Hull.closed (singular_ready h sq V).2 S.residue⟩

#print axioms ordinary_ready
#print axioms singular_ready
#print axioms supported_ready

end Hyperbolic
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
