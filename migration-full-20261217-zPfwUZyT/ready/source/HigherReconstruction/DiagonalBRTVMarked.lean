import HigherReconstruction.DiagonalBRTVInputs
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

namespace Orlov
variable {S : Singularity k R} {M : Matrices F}
    (o : Orlov s S M) (t : Presentation S Z K) (hc : Table.Karoubi.closed (free F).dg)

/-- The same dg path is retained from the folded matrix category to
the full enhancement, with an explicit H⁰ isomorphism leg at Sing. -/
def route (a : Affine F) : Route (free F) Z.world.enhancement :=
  (M.raw hc).trans ((o.forward a).symm.trans
    ((Route.identityLeg S.model).trans t.identify.symm))

theorem marked (nz : F ≠ 0) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) (co : o.Coker) (pv : Koszul s S) :
    (o.route t hc (affine nz)).carries (point hb) K := by
  exact ⟨_,M.raw_at hc (point hb),_,co (affine nz) (point hb),_,
    Route.identifies (pv (parameters k I) nz h b hb),t.residue⟩

/-- The supported route itself is *not* an input. The comparison
for the full enhancement, the Koszul arrow and a cone dictionary
suffice. The differential and all signed shifts already live on
actual homogeneous matrices. -/
theorem supported (nz : F ≠ 0) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) (co : o.Coker) (pv : Koszul s S)
    (eq : Slice.ExactTriangles (o.route t hc (affine nz))) :
    Nonempty (Route (framed (algebraMap k (P k I))
      (Cones.Thick (algebraMap k (P k I)) (point hb)))
      (Z.full (L.thickOf K)).world.enhancement) :=
  eq.restricted (o.marked t hc nz h hb co pv)

#print axioms route
#print axioms marked
#print axioms supported
end Orlov
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
