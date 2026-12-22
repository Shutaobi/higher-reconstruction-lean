import HigherReconstruction.DiagonalBRTVPresentation
import HigherReconstruction.DiagonalBRTVFiniteRoute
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

variable [IsLocalRing R] {S : Singularity k R}

/-- Intrinsic criterion on the chosen enhanced singularity category. -/
def AtClosedPoint (S : Singularity k R) : Prop :=
  ∀ x, S.model.dg.Hull S.residue x ↔ FiniteDimensional k (S.model.dg.Hom x x 0)

omit [Fintype I] [DecidableEq I] in
/-- §3.2 lines 1377–1389. Transfer the finite-end criterion through
the same presentation equivalence that carries the residue module.
Its proof uses the stable-Hom description, the support theorem for
hypersurfaces, and the checked cone dictionary for this enhancement. -/
theorem finite_at_point [IsNoetherianRing R]
    {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
    (s : Fibre k R F) (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (t : Presentation S Z K) (c : Z.ConeConvention) {η : Cat.Rep k R O}
    (g : η.Geometry L K) : AtClosedPoint S := by
  letI := s.residue_finite sq
  intro x
  obtain ⟨u,hu⟩ := t.identify.total.2 x
  refine (t.identify.hull_iff t.residue hu).symm.trans ?_
  exact (c.hull_iff K u).trans ((Iff.of_eq (congrFun g.finite_eq u).symm).trans
    ((Route.fin_obj Z.world u).trans (t.identify.fin hu 0)))

variable {R' : Type u} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    {T : Singularity k R'} (a : AtClosedPoint S) (b : AtClosedPoint T)
    (r : Route S.model T.model)
include a b r

theorem supported_iff {x : S.model.Obj} {y : T.model.Obj} (h : r.carries x y) :
    S.model.dg.Hull S.residue x ↔ T.model.dg.Hull T.residue y :=
  (a x).trans ((r.fin h 0).trans (b y).symm)

/-- The image of the residue field generates exactly the target
residue hull. The image need *not* be the target residue object. -/
theorem residue_generates {y : T.model.Obj} (h : r.carries S.residue y) :
    T.model.dg.Hull y = T.model.dg.Hull T.residue := by
  funext v
  obtain ⟨u,hu⟩ := r.total.2 v
  exact propext ((r.hull_iff h hu).symm.trans (supported_iff a b r hu))

theorem on_hulls : Nonempty (Route S.supported T.supported) :=
  Slice.restrict r _ _ (fun _ _ h => supported_iff a b r h)

#print axioms finite_at_point
#print axioms residue_generates
#print axioms on_hulls

end Hyperbolic
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
