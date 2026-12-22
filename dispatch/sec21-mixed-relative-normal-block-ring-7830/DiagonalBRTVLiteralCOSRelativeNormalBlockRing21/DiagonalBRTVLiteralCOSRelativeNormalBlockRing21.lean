import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawUnitRead21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBlockDifferential21

/-! The ordinary relative normalization on the exact original reindexed
blocks. The already specified singleton marks are *local* vertices.
Neither a global identity relation for any vertex nor differential
descent is asserted here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

def relativeOldBlock21 (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    List S.labels.Label :=
  b.val.map (relativeRawLabelEquiv21 S).symm

variable (K : Type) [Field K]

inductive RelativeNormalBlockRel21 :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →
      RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) → Prop
  | vertex (i : Slot.{0}) :
      RelativeNormalBlockRel21
        (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] *
          bareCobOneBlock21 K [relativeRawUnitLetter21 S i])
        (bareCobOneBlock21 K [relativeRawUnitLetter21 S i])
  | orthogonal (i j : Slot.{0}) (_hne : i ≠ j) :
      RelativeNormalBlockRel21
        (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] *
          bareCobOneBlock21 K [relativeRawUnitLetter21 S j]) 0
  | left (i j : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
      (_hp : S.matrixIncidence.Path i j (relativeOldBlock21 S b)) :
      RelativeNormalBlockRel21
        (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * bareBlock21 K b) (bareBlock21 K b)
  | right (i j : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
      (_hp : S.matrixIncidence.Path i j (relativeOldBlock21 S b)) :
      RelativeNormalBlockRel21
        (bareBlock21 K b * bareCobOneBlock21 K [relativeRawUnitLetter21 S j]) (bareBlock21 K b)
  | off (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
      (_hp : ¬ ∃ i j, S.matrixIncidence.Path i j (relativeOldBlock21 S b)) :
      RelativeNormalBlockRel21 (bareBlock21 K b) 0
  | high (i : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
      (_hu : relativeRawUnitLetter21 S i ∈ b.val) (_hl : 2 ≤ b.val.length) :
      RelativeNormalBlockRel21 (bareBlock21 K b) 0

abbrev RelativeNormalBlockAlgebra21 := RingQuot (RelativeNormalBlockRel21 S K)

def relativeNormalBlockMk21 :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₐ[K] RelativeNormalBlockAlgebra21 S K :=
  RingQuot.mkAlgHom K (RelativeNormalBlockRel21 S K)

theorem relativeNormalBlockMk_rel21 {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (r : RelativeNormalBlockRel21 S K x y) :
    relativeNormalBlockMk21 S K x = relativeNormalBlockMk21 S K y :=
  RingQuot.mkAlgHom_rel K r

#print axioms RelativeNormalBlockRel21
#print axioms relativeNormalBlockMk_rel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
