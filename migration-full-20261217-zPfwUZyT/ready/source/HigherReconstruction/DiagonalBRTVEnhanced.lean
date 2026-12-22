import HigherReconstruction.DiagonalBRTVUniversal
import HigherReconstruction.DiagonalBRTVProjective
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

namespace Source
variable [CharZero k]

/-- Comparison inputs for one specified ring presentation. The triangle
convention refers only to Z, not to the equivalence with the normalized
matrices. A side condition on the original equation (nonzero) is kept
as a separate hypothesis of the application. -/
structure Enhanced (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
    (Z : Cat.DG k L) (K : O) where
  singular : Singularity k R
  matrices : Matrices A.normalized.potential
  original : Presentation singular Z K
  orlov : Orlov (presentation A e) singular matrices
  coker : orlov.Coker
  pv : Koszul (presentation A e) singular
  cones : Z.ConeConvention

variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}

def Enhanced.citations (U : Enhanced A e Z K) (nz : A.potential ≠ 0) :
    Citations A e nz Z K :=
  ⟨U.singular,U.matrices,U.original,U.orlov,U.coker,U.pv,Slice.exact_of_cones _ U.cones⟩

theorem Enhanced.supported (U : Enhanced A e Z K) (nz : A.potential ≠ 0) :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  (U.citations nz).supported

#print axioms Enhanced.citations
#print axioms Enhanced.supported
#check Enhanced.supported
end Source

end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
