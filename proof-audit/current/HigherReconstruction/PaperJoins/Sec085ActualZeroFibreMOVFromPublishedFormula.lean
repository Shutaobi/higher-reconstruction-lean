import HigherReconstruction.PaperJoins.Sec085ActualZeroMomentFinitePeirceLength

/-! The only external MOV input is its cleared Hilbert polynomial on
the literal homogeneous ordinary zero-fibre Peirce pieces. The finite
grade pieces, their sum/read, and their relation to actual path-length
words are now constructed from the original specialized presentation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open scoped BigOperators
attribute [local instance] Transfer.Fibre.residue
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable (K : Type) [Field K] [CharZero K]

def actualZeroFibreMOVPathPieces85 :
    V → V → Fin 12 → Submodule K (Transfer.Fibre.Spec (0:K)) :=
  Length.zeroMomentPeirceLengthPieces85 (Transfer.Fibre.arrows (0:K))

def actualZeroFibreMOVPublishedFormula85 : Prop :=
  MOV.PolynomialCleared (MOV.seriesPoly (actualZeroFibreMOVPathPieces85 K))

def actualZeroFibreMOVFromPublishedFormula85
    (pub : actualZeroFibreMOVPublishedFormula85 K) :
    OriginalZeroFibreMOVPolynomialRead85 K where
  n := 12
  pieces := actualZeroFibreMOVPathPieces85 K
  grading := Length.zeroMomentPeirceLengthEquiv85 (Transfer.Fibre.presented (0:K))
  read := Length.zeroMomentPeirceLengthRead85 (Transfer.Fibre.presented (0:K))
  formula := pub

#print axioms actualZeroFibreMOVFromPublishedFormula85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
