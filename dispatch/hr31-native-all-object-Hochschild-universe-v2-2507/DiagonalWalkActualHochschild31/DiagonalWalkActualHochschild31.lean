import HigherReconstruction.DiagonalWalkFiniteMatrixSquare31
import HigherReconstruction.DiagonalWalkFiniteLabels31
import HigherReconstruction.DiagonalSignedChooseFrameDG31
import HigherReconstruction.DiagonalWalkMultilinearDiff31

/-! The full signed Walk Hochschild cochain complex of any small dg
Table in the original panel universes. Neither arity nor labels are
truncated: the proof reduces each single tested word by its actual
finite labels, not the input coefficient product. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open Characteristic.DiagonalBar.ChooseFrame31 DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,max u v,w} k S}
variable {r : ℤ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 4350
set_option synthInstance.maxHeartbeats 155000

theorem finiteRawDiff31_square [Fintype S] [DecidableEq S] (f : RawTerms31 L r)
    (hf : Multilinear (rawCoeff31 f)) :
    rawDiff31 L (r+1) (rawDiff31 L r f) = 0 :=
  finiteRawDiff31_square_of_frame (chosenFrame31.{u,max v w} (matrixAlgebra31 L)) f hf

theorem rawDiff31_square (f : RawTerms31 L r) (hf : Multilinear (rawCoeff31 f)) :
    rawDiff31 L (r+1) (rawDiff31 L r f) = 0 := by
  classical
  apply rawDiff31_square_reduce_finite f hf
  intro Q a ha
  exact finiteRawDiff31_square a ha

theorem multilinearDiff31_square (f : multilinearTerms31 L r) :
    multilinearDiff31 L (r+1) (multilinearDiff31 L r f) = 0 := by
  apply Subtype.ext
  exact rawDiff31_square f.val f.property

def actualWalkHochschild31 (L : Table.{u,max u v,w} k S) : Cochain.{u,max u v w} k where
  X r := multilinearTerms31 L r
  d := multilinearDiff31 L
  dd _ a := multilinearDiff31_square a

#print axioms finiteRawDiff31_square
#print axioms rawDiff31_square
#print axioms multilinearDiff31_square
#print axioms actualWalkHochschild31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
