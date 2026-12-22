import HigherReconstruction.DiagonalKnorrerStep
import HigherReconstruction.DiagonalKnorrerConvention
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

variable {I' : Type u} [Fintype I'] [DecidableEq I'] {G : P k I'}
    {m n : ℕ} {e : rings F m ≃ₐ[k] rings G n}
    {R' : Type u} [CommRing R'] [Algebra k R']
    {s : Fibre k R F} {s' : Fibre k R' G} {S : Singularity k R} {S' : Singularity k R'}

/-- BRTV on the *same* complete local ring, with its two exact
presentations through the supplied stable algebra isomorphism e.
No dg map between unrelated rings or compatibility between two
different equivalences is assumed. -/
structure Common (e : rings F m ≃ₐ[k] rings G n) where
  singular : Singularity k (rings F m)
  left : Orlov (Fibre.ofEquiv (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m)) singular (ordinary (iterate F m))
  right : Orlov (Fibre.ofEquiv e) singular (ordinary (iterate G n))

variable (K : Periodicity k) (h : F ≠ 0) (h' : G ≠ 0)
    (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sq' : G ∈ IsLocalRing.maximalIdeal (P k I')^2)

/-- The complete chain of comparisons, with the orientation of e
visible in the two quotient presentations of the middle term. -/
def compare (E : Common e) : Route (ordinary F).model (ordinary G).model :=
  ((tower K h sq m).trans (E.left.forward (affine (iterate_nz h m))).symm).trans
    ((E.right.forward (affine (iterate_nz h' n))).trans (tower K h' sq' n).symm)

/-- §3.2 (iii)→(iv), before passage to a model of perfect modules. -/
def compare_full (E : Common e) (V : Orlov s S (ordinary F)) (V' : Orlov s' S' (ordinary G)) :
    Route S.model S'.model :=
  ((V.forward (affine h)).trans (compare K h h' sq sq' E)).trans
    (V'.forward (affine h')).symm

#print axioms compare
#print axioms compare_full
#check compare_full

end Hyperbolic
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
