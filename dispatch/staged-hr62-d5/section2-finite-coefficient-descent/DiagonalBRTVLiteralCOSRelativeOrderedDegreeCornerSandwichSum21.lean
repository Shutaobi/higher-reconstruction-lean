import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedDegreeCornerRawLift21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalIntegralExhausts21

/-! The actual μ image of the chosen raw homogeneous lift is a
finite sum of words between the same two original local units.
Every inside word in its support has the fixed original degree.
Some of these words may be rejected by the ordered filter; nothing
here identifies their sum with the readback range. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
open scoped BigOperators
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

abbrev relativeCOSOrderedRawSandwichedWordValue21 (i j : Slot.{0})
    (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K
    (rawCobBlockWord21 K (relativeCOSLocalUnitBlock21 S i ::
      (FreeMonoid.toList w ++ [relativeCOSLocalUnitBlock21 S j])))

theorem relativeCOSOrderedRawUnitSandwich_wordSum21 (i j : Slot.{0})
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalBlockMk21 S K (relativeCOSOrderedRawUnitSandwich21 S K i j x) =
      Finsupp.linearCombination K (relativeCOSOrderedRawSandwichedWordValue21 S K i j)
        (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x) := by
  let F := relativeNormalOrderedCornerProject21 S K i j
  let v := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x
  let f (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :=
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K (FreeMonoid.toList w))
  have h : F (relativeNormalBlockMk21 S K x) = F (Finsupp.linearCombination K f v) :=
    congrArg F (relativeNormalWordSum21 S K x)
  rw [relativeCOSOrderedRawUnitSandwich_mk21 S K i j x]
  refine h.trans ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro w hw
  apply congrArg (fun z : RelativeNormalBlockAlgebra21 S K => (v w) • z)
  calc
    F (f w) = relativeNormalBlockMk21 S K
        (relativeCOSOrderedRawUnitSandwich21 S K i j (rawCobBlockWord21 K (FreeMonoid.toList w))) :=
      (relativeCOSOrderedRawUnitSandwich_mk21 S K i j _).symm
    _ = relativeCOSOrderedRawSandwichedWordValue21 S K i j w :=
      congrArg (relativeNormalBlockMk21 S K)
        (relativeCOSOrderedRawUnitSandwich_onWord21 S K i j (FreeMonoid.toList w))

theorem relativeCOSOrderedDegreeCorner_finiteSandwichSum21 (i j : Slot.{0}) (n : ℤ)
    (z : ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n)) :
    ∃ x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S),
      x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n ∧
      (∀ w ∈ (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x).support,
        rawCobBlockWeight21 (FreeMonoid.toList w) = n) ∧
      z.val = Finsupp.linearCombination K (relativeCOSOrderedRawSandwichedWordValue21 S K i j)
        (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x) := by
  obtain ⟨x,hx,_,hμ⟩ := relativeCOSOrderedDegreeCorner_rawLift21 S K i j n z
  exact ⟨x,hx,(mem_rawCobIntegralPiece21 (k:=K) n x).1 hx,
    hμ.symm.trans (relativeCOSOrderedRawUnitSandwich_wordSum21 S K i j x)⟩

#print axioms relativeCOSOrderedRawUnitSandwich_wordSum21
#print axioms relativeCOSOrderedDegreeCorner_finiteSandwichSum21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
