import HigherReconstruction.DiagonalSignedChooseFrameDG31
import HigherReconstruction.DiagonalSignedRealWalkOperations31

/-! The actual graded model and original Gerstenhaber convention on
every singleton dg category, using its own chosen homogeneous basis.
This does not supply any multicategory restriction or density theorem. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.ChooseFrame31
open PointRecovery.Morita PointRecovery.Morita.Hoch
open DiagonalBar.Paint.Signed
universe u v
variable {k : Type u} [Field k]
variable (U : DiagonalDGA.Algebra.{u,max u v} k)
set_option maxHeartbeats 700000

def chosenSingletonHHModel31 :
    Hoch.Model.{u,max u v,0,(max u v)+1} (Table.single U) :=
  actualSignedWalkModel31.{u,max u v,(max u v)+1} (chosenFrame31 U)

def chosenSingletonHHGraded31 : Graded.{u,max u v,(max u v)+1} (chosenSingletonHHModel31 U) :=
  actualSignedWalkGraded31.{u,max u v,(max u v)+1} (chosenFrame31 U)

theorem chosenSingletonHHBracket31 : Graded.Gerstenhaber.{u,max u v,(max u v)+1} (chosenSingletonHHGraded31 U) :=
  actualSignedWalkGerstenhaber31.{u,max u v,(max u v)+1} (chosenFrame31 U)

def chosenSingletonHHCoordinates31 :
    Paint.MonoObject.Coordinates.{u,max u v,(max u v)+1} (chosenSingletonHHModel31 U) (chosenFrame31 U) :=
  Graded.coordinates.{u,max u v,(max u v)+1} (chosenFrame31 U) (chosenSingletonHHGraded31 U) (chosenSingletonHHBracket31 U)

#print axioms chosenSingletonHHModel31
#print axioms chosenSingletonHHGraded31
#print axioms chosenSingletonHHBracket31
#print axioms chosenSingletonHHCoordinates31
end HigherReconstruction.Characteristic.DiagonalBar.ChooseFrame31
end
