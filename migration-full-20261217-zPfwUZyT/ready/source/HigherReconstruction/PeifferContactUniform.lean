import HigherReconstruction.DiagonalPaintAtlas
import HigherReconstruction.PeifferContactFrame

/-! # Specialization with no individual Hochschild framing hypotheses
One uniform model and the two individual MF routes suffice. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open Characteristic.K Characteristic.K.HExt.Polar PointRecovery.Morita
universe u
variable {k : Type u} [Field k] [CharZero k]
  {I J I' J' : Type u} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  [Fintype J] [Fintype J']
  {X Y : World.{u,u+1} k} {i : X.O} {j : Y.O}

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500


namespace SplitFrame
variable (L : Hoch.Uniform.{u,u} k) (A : Split k I J)
  (x : Route A.normalized.chart.geometry (closedWorld X i).enhancement)

def uniform : SplitFrame L.panels A X i where
  mf := x
  frame := (A.normalized.chart.rawOf L).presentation

variable (B : Split k I' J')
    (y : Route B.normalized.chart.geometry (closedWorld Y j).enhancement)

include x y L in
theorem uniform_point (sq : ∃ c : k, c*c = -1)
    (p : Path (closedWorld X i) (closedWorld Y j)) :
    A.normalized.Recovered B.normalized :=
  (uniform (X:=X) (i:=i) L A x).point (uniform (X:=Y) (i:=j) L B y) sq p

#print axioms uniform
#print axioms uniform_point
end SplitFrame
end HigherReconstruction.Periodic.Cat

