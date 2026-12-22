import HigherReconstruction.DiagonalSelectedTwCanonical
import HigherReconstruction.KXMark
/-! The active slot marks and the two singleton units are transported
from the original selected ShiftRows, rather than newly postulated over
the target coefficient field. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.ActiveRows BarTriangular BarVariation BarCoderivation
open scoped Classical
variable {k l h : Type} [Field k] [Field l] [Field h] {D : Category.{0,0,1} k}
    {E T : D.Obj} (S : ShiftRows D E T) {N : ℕ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5500
variable {L : Layout Slot.{0} N}
    {e t : Slot.{0}} {V : Type} {a : V → ℤ}
    (R : ChosenGenerator k S.labels.Label V N S.matrixIncidence t)
    (v : R.Valid L orig e S.labels.degree a)
    (z : ContactDescent.Small.Minimal S.labels.degree R.base)
    (binary : S.Binary R.base)
    (R₀ : ChosenGenerator l S.labels.Label V N S.matrixIncidence t)
    (f : l →+* k) (j : l →+* h) (same : R₀.change f = R)
    (align : ∀ x, L.shift x = x.2.down)
    (W₀ : Fin 4 × Fin N → ShiftMark l S.labels.Label)
    (again : ∀ a, (W₀ a).change f = S.shiftRow (L.atSlot a.1 a.2))

include z binary same align again in
theorem slot_over :
    FiniteTw.Whole.SlotMarks L orig S.matrixIncidence S.labels.degree S.unitLabel (R₀.change j).base := by
  intro b i _
  let x := L.atSlot b i
  let s := W₀ (b,i)
  have eq : s.change f = S.shiftRow x := again (b,i)
  have m : s.unitTarget = Finsupp.single (S.unitLabel x) 1 := by
    have r := (congrArg ShiftMark.unitTarget eq).trans (S.shift_units x).2
    apply ContactDescent.Small.row_inj f
    rw [row_single,map_one]
    exact r
  rw [align]
  refine ⟨s.change j,negBit (x.2.down-1),?_,?_⟩
  · apply (ShiftMark.change_valid s S.matrixIncidence S.labels.degree _ _ _ _ _ R₀.base j).mpr
    apply (ShiftMark.change_valid s S.matrixIncidence S.labels.degree _ _ _ _ _ R₀.base f).mp
    change (s.change f).Valid _ _ (orig x) x x.2.down
      (negBit (x.2.down-1)) (negBit (-x.2.down-1)) (R₀.change f).base
    rw [eq,same]
    exact S.valid z binary _
  · change rowChange j S.labels.Label s.unitTarget = Finsupp.single (S.unitLabel x) 1
    rw [m,row_single,map_one]

include v z binary same align again in
theorem source_marks (p : S.GenuinePair R L e) :
    FiniteTw.Whole.SlotMarks L orig S.matrixIncidence S.labels.degree S.unitLabel (R₀.change j).base ∧
    Nonempty (Mark L S.unitLabel t 0 (R₀.change j).cells.t) ∧
    Nonempty (Mark L S.unitLabel e 1 (R₀.change j).cells.e) :=
  ⟨S.slot_over R z binary R₀ f j same align W₀ again,S.pair_over R v z R₀ f j same p⟩

#print axioms slot_over
#print axioms source_marks
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end
