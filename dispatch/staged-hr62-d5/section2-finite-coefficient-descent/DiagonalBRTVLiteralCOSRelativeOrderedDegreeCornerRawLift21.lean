import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawUnitSandwichLinear21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalOrderedCornerProject21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedCorner21

/-! A value in the same absorbing corner and the same degree image
has an actual homogeneous raw lift. The two genuine local units
preserve the degree, and their μ image performs the original
ordered corner projection; no assertion of generation by accepted
words or surjectivity of the ordered word quotient is made. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawUnitSandwich_mk21 (i j : Slot.{0})
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalBlockMk21 S K (relativeCOSOrderedRawUnitSandwich21 S K i j x) =
      relativeNormalOrderedCornerProject21 S K i j (relativeNormalBlockMk21 S K x) := by
  rw [relativeCOSOrderedRawUnitSandwich_apply21 S K i j x]
  change relativeNormalBlockMk21 S K
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * x *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S j]) =
    relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) *
      relativeNormalBlockMk21 S K x *
      relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S j])
  rw [map_mul, map_mul]

theorem relativeCOSOrderedDegreeCorner_rawLift21 (i j : Slot.{0}) (n : ℤ)
    (z : ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n)) :
    ∃ x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S),
      x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n ∧
      relativeCOSOrderedRawUnitSandwich21 S K i j x ∈
        rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n ∧
      relativeNormalBlockMk21 S K (relativeCOSOrderedRawUnitSandwich21 S K i j x) = z.val := by
  have hz : z.val ∈ (rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n).map
      (relativeNormalBlockMk21 S K).toLinearMap := z.property.2
  obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hz
  have hm : relativeNormalBlockMk21 S K x = z.val := he
  have hcorner := (relativeProjectedCorner_mem21 S K i j z.val).1 z.property.1
  refine ⟨x,hx,relativeCOSOrderedRawUnitSandwich_memIntegral21 S K i j n hx,?_⟩
  rw [relativeCOSOrderedRawUnitSandwich_mk21 S K i j x, hm]
  change relativeProjectedVertex21 S K i * z.val * relativeProjectedVertex21 S K j = z.val
  rw [hcorner.1, hcorner.2]

#print axioms relativeCOSOrderedRawUnitSandwich_mk21
#print axioms relativeCOSOrderedDegreeCorner_rawLift21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
