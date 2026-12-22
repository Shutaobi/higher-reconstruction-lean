import HigherReconstruction.DiagonalBRTVEligible
import HigherReconstruction.DiagonalBRTVThickIff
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

namespace Source.Raw
variable [CharZero k] {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
    (U : Raw A e Z K) (nz : A.potential ≠ 0)

def comparison : Singularity.Comparison A e U.singular := ⟨U.orlov,U.coker,U.pv⟩

/-- The presentation supplied for §4.1 only identifies the ambient
singularity with its chosen model. Its restriction to thick(k) is
derived from the very same route and the named residue field. -/
theorem induced :
    Nonempty (Route (Z.full (L.thickOf K)).world.enhancement U.singular.supported) := by
  rw [← U.cones.hull_eq]
  exact U.original.identify.on_hull U.original.residue

include U nz

theorem eligible : Z.world.enhancement.dg.Pretriangulated ∧
    Table.Karoubi.closed Z.world.enhancement.dg :=
  ⟨U.original.identify.pre.mpr (U.comparison.all_pre nz),
    U.original.identify.karoubi.mpr (U.comparison.complete nz)⟩

/-- Applies to arbitrary M, without a matching condition, a nonfree
assumption or an ambient generating hypothesis on M. -/
theorem eligible_cut (M : O) :
    (Z.full (L.thickOf M)).world.enhancement.dg.Pretriangulated ∧
      Table.Karoubi.closed (Z.full (L.thickOf M)).world.enhancement.dg := by
  rw [← U.cones.hull_eq]
  exact ⟨Table.Hull.pre M (U.eligible nz).1, Table.Hull.closed (U.eligible nz).2 M⟩

#print axioms comparison
#print axioms induced
#print axioms eligible
#print axioms eligible_cut
end Source.Raw
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
