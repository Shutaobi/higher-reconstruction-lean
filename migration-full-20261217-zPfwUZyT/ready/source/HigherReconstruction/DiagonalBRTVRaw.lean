import HigherReconstruction.DiagonalBRTVOrdCoker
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

/-- Fixed source and target presentations of the singularity category.
No free-to-projective comparison, triangulated functor on the zigzag,
or choice of MF model is part of this input. The one named external
dg comparison lands on the literal ordinary matrix table. -/
structure Raw (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
    (Z : Cat.DG k L) (K : O) where
  singular : Singularity k R
  original : Presentation singular Z K
  orlov : Orlov (presentation A e) singular (ordinary A.normalized.potential)
  coker : orlov.Entry
  pv : Koszul (presentation A e) singular
  cones : Z.ConeConvention

variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}

def Raw.enhanced (U : Raw A e Z K) : Enhanced A e Z K :=
  ⟨U.singular,ordinary A.normalized.potential,U.original,U.orlov,U.orlov.by_entry U.coker,
    U.pv,U.cones⟩

theorem Raw.supported (U : Raw A e Z K) (nz : A.potential ≠ 0) :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  U.enhanced.supported nz

#print axioms Raw.enhanced
#print axioms Raw.supported
#check Raw.supported
end Source
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
