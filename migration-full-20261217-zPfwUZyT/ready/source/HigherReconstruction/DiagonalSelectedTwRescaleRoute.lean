import HigherReconstruction.DiagonalSelectedTwRescaleRows
/-!
# A graded dg equivalence over a fixed quotient
The lifted change and its inverse act on literal integral graded
entries. The two route markings below use the very same factors.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open scoped Classical
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
    {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
    (a : Lift s t)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 8000
open Characteristic.Upper DiagonalTower

def functor : QuasiEquivalence (ordinary F).model (ordinary G).model where
  obj := a.image
  arrow :=
    { f := a.rows
      one := a.action_one
      mul := fun d x y => a.action_product d x y
      quasi := fun q r => ConeTransport.strictIso (a.rows q r)
        (fun n => (a.action q r n).bijective) }
  dense y := by
    refine ⟨a.back.image y,?_⟩
    change Nonempty ((ordinary G).model.dg.Match (a.image (a.back.image y)) y)
    rw [a.object_right]
    exact ⟨Table.Match.refl _ _⟩

def route : Route (ordinary F).model (ordinary G).model :=
  Route.forward a.functor

theorem marked (x : Label F) : a.route.carries x (a.image x) :=
  ⟨Table.Match.refl _ _⟩

theorem inverse_marked (y : Label G) : a.route.symm.carries y (a.back.image y) := by
  change Nonempty ((ordinary G).model.dg.Match (a.image (a.back.image y)) y)
  rw [a.object_right]
  exact ⟨Table.Match.refl _ _⟩

theorem back_marked (x : Label F) : a.back.route.carries (a.image x) x := by
  change Nonempty ((ordinary F).model.dg.Match (a.back.image (a.image x)) x)
  rw [a.object_left]
  exact ⟨Table.Match.refl _ _⟩

#print axioms functor
#print axioms route
#print axioms marked
#print axioms inverse_marked
#print axioms back_marked
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
