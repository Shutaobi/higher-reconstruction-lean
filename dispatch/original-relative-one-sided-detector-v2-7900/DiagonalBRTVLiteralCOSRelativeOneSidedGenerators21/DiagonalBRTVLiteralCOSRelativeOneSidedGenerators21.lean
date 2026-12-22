import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import HigherReconstruction.DiagonalBRTVLiteralCOSUpperMatrixMap21

/-! A one-sided coefficient test on the literal raw mixed words. The two chosen
local vertices read as the two diagonal matrix units; a chosen original arrow
reads in the upper-right entry. This is only an ordinary detector, not a dg
target or a replacement for the mixed comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeRawUnitLetter_inj21 :
    Function.Injective (relativeRawUnitLetter21 S) := by
  intro i j h
  exact congrArg S.matrixIncidence.source ((relativeRawLabelEquiv21 S).injective h)

theorem relativeRawLetter_slot_inj21 (i j : Slot.{0}) (n : ℤ) :
    Function.Injective (relativeRawLetter21 S i j n) := by
  intro a b h
  exact (S.place i j n).injective ((relativeRawLabelEquiv21 S).injective h)

variable (K : Type) [Field K]

def relativeSingleBlockCoord21 (a : Sigma (relativeRawDegreeIndex21 S))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) : K :=
  if b.val = [a] then 1 else 0

theorem relativeSingleBlockCoord_onAtom21 (a b : Sigma (relativeRawDegreeIndex21 S)) :
    relativeSingleBlockCoord21 S K a (unitBlock21 b) = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst b
    simp [relativeSingleBlockCoord21,unitBlock21]
  · have hn : [b] ≠ [a] := fun e => h (List.cons.inj e).1
    change (if [b] = [a] then (1 : K) else 0) = if b = a then 1 else 0
    rw [if_neg hn,if_neg h]

theorem relativeSingleBlockCoord_long_zero21 (a : Sigma (relativeRawDegreeIndex21 S))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) (h : 2 ≤ b.val.length) :
    relativeSingleBlockCoord21 S K a b = 0 := by
  unfold relativeSingleBlockCoord21
  apply if_neg
  intro eq
  have n := congrArg List.length eq
  change b.val.length = 1 at n
  omega

def relativeOneSidedBlockCoord21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n)
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) : CosUpper21 K K :=
  cosUpperMk21 K K
    (relativeSingleBlockCoord21 S K (relativeRawUnitLetter21 S i) b)
    (relativeSingleBlockCoord21 S K (relativeRawLetter21 S i j n a) b)
    (relativeSingleBlockCoord21 S K (relativeRawUnitLetter21 S j) b)

theorem relativeOneSidedBlockCoord_vertex21 (i j : Slot.{0}) (hij : i ≠ j)
    (n : ℤ) (a : S.rankIdx i j n) (r : Slot.{0}) :
    relativeOneSidedBlockCoord21 S K i j n a (unitBlock21 (relativeRawUnitLetter21 S r)) =
      cosUpperMk21 K K (if r = i then 1 else 0) 0 (if r = j then 1 else 0) := by
  have hn : relativeRawUnitLetter21 S r ≠ relativeRawLetter21 S i j n a :=
    (relativeRawLetter_noUnit21 S i j hij n a r).symm
  simp only [relativeOneSidedBlockCoord21,relativeSingleBlockCoord_onAtom21,
    (relativeRawUnitLetter_inj21 S).eq_iff,if_neg hn]

theorem relativeOneSidedBlockCoord_arrow21 (i j : Slot.{0}) (n : ℤ)
    (a b : S.rankIdx i j n) :
    cosUpperOff21 K K
      (relativeOneSidedBlockCoord21 S K i j n a (unitBlock21 (relativeRawLetter21 S i j n b))) =
      if b = a then 1 else 0 := by
  simp only [relativeOneSidedBlockCoord21,cosUpperOff_mk21,relativeSingleBlockCoord_onAtom21,
    (relativeRawLetter_slot_inj21 S i j n).eq_iff]

def relativeOneSidedRawCoord21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n) :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₐ[K] CosUpper21 K K :=
  FreeAlgebra.lift K (relativeOneSidedBlockCoord21 S K i j n a)

theorem relativeOneSidedRawCoord_block21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n)
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    relativeOneSidedRawCoord21 S K i j n a (bareBlock21 K b) =
      relativeOneSidedBlockCoord21 S K i j n a b :=
  FreeAlgebra.lift_ι_apply (R:=K) _ b

theorem relativeOneSidedRawCoord_atom21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n)
    (v : Sigma (relativeRawDegreeIndex21 S)) :
    relativeOneSidedRawCoord21 S K i j n a (bareCobOneBlock21 K [v]) =
      relativeOneSidedBlockCoord21 S K i j n a (unitBlock21 v) := by
  have h : bareCobOneBlock21 K [v] = bareBlock21 K (unitBlock21 v) := by
    rw [bareCobOneBlock21,dif_neg (List.cons_ne_nil _ _),unitBlock21]
  rw [h,relativeOneSidedRawCoord_block21]

#print axioms relativeRawUnitLetter_inj21
#print axioms relativeRawLetter_slot_inj21
#print axioms relativeSingleBlockCoord_onAtom21
#print axioms relativeSingleBlockCoord_long_zero21
#print axioms relativeOneSidedBlockCoord_vertex21
#print axioms relativeOneSidedBlockCoord_arrow21
#print axioms relativeOneSidedRawCoord_block21
#print axioms relativeOneSidedRawCoord_atom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
