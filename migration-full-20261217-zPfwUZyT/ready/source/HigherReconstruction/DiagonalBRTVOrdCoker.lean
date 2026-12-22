import HigherReconstruction.DiagonalBRTVEntryCok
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


variable [IsLocalRing R]
    {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
    {s : Fibre k R F} {b : I → P k I}

variable {S : Singularity k R}

namespace Orlov
variable (O : Orlov s S (ordinary F))

/-- Inverse-cokernel normalization on ordinary matrix factorizations
of the original Cartier divisor, after the chosen isomorphism of
the quotient with R. Separate from the abstract dg equivalence. -/
def Entry : Prop :=
  ∀ (a : Affine F) (Q : Z2.Factor (P k I) F),
    (O.forward a).carries (S.coh.atModule (s.entryCok Q)) (ULift.up Q)

omit [DecidableEq I] [IsLocalRing R] in
theorem by_entry (h : O.Entry) : O.Coker := by
  intro a V
  obtain ⟨m⟩ := S.coh.matching (X:=s.cokernel V) (Y:=s.entryCok (Z2.fold V)) (s.isoCok V)
  exact (O.forward a).replete m.rev (Table.Match.refl _ _) (h a (Z2.fold V))

#print axioms Entry
#print axioms by_entry
end Orlov
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
