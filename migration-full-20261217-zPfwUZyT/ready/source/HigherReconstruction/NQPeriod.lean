import HigherReconstruction.NQCut
import HigherReconstruction.D5GeoPointPeriod

/-!
# The period belongs to the actual object, not to a different chart

Read every graded factorization in the same normalized enhancement,
apply the period of its *literal* integer unrolling, then conjugate
by the selected degree-zero stable isomorphism, including both
boundary certificates for the inverse. No centrality is assumed.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open Characteristic.K.HExt.Polar
open Periodic FiniteQuotient
set_option maxRecDepth 14500
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 270000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] {E : Equation k I R}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ)

local notation "P₀" => BRTV.Fibre.ofEquiv E.coords
local notation "S₄" => MvPowerSeries I k

open D5Contact.Formal.Geometry.Fibre
open PeriodFold

def at_period (image : ExactImage R Y.G Γ) (y : Y.O) :
    PeriodUnit (Y.B.endDG y) (-2) := by
  letI := ambientAlgebra E
  let V := p.probe y
  let U := originalFrame (hyp E) V
  letI : Module R (Fold.cok V) := modR (hyp E) V
  letI : Module.Finite R (Fold.cok V) := finR (hyp E) V
  letI : IsScalarTower S₄ R (Fold.cok V) :=
    IsScalarTower.of_algebraMap_smul (act_eq (hyp E) (Fold.killed V))
  let q₀ := p.source.atModule (M:=Fold.cok V) U image
  let q := Cat.DG.Interval.across Y.B (p.assigned y).back0 q₀
  exact ((Graded.path q).period (MF.Roll.period k (coded (hyp E) V))).reverse

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG
set_option maxRecDepth 15000
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 225000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]

open Characteristic.K.HExt.Polar
attribute [local instance] Original.add Original.mod Original.finite
  Common.add Common.mod Common.finite

namespace Original
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Original E M K m)

def exactPeriod : PeriodUnit a.component.endpoint (-2) :=
  a.original.at_period a.image (a.f a.Q)

theorem derived_cut (n : ¬Module.Free R M) :
    Nonempty (Cat.Path (K.model (full ((C R M).data k))).Z.finite
      (Cat.closedWorld a.sg a.point)) :=
  a.recover_column n a.exactPeriod

end Original
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.at_period
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.exactPeriod
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.derived_cut
