import HigherReconstruction.HHBarCharPrismOriginalRawAdjacentEnumeration31
import HigherReconstruction.HHBarCharPrismOriginalRawInsideSlotSum31
import HigherReconstruction.HHBarCharPrismOriginalWordParitySlotLinear31

/-! The original constant merge row on a fixed raw path is precisely
the sum over its adjacent positions, not an additional support or
naturality hypothesis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

variable {g : A → ℤ}

def originalPrismWordAdjacentValue31 (D : RawDG k g) (F : Path k A → L k A)
    (u : OriginalPrismWordAdjacentSlot31 k A) : L k A :=
  F (originalPrismWordSignedPrefix31 g u.pre ++
    ((D.mul (parityX g u.left) u.right, u.sourceTag) :: u.post))

private theorem originalPrismWordAdjacentSum_cons_cons31 (D : RawDG k g)
    (F : Path k A → L k A) (a b : L k A) (j l : Bool) (v : Path k A) :
    ((originalPrismWordAdjacentSlots31 ((a, j) :: (b, l) :: v)).map
      (originalPrismWordAdjacentValue31 D F)).sum =
      F ((D.mul (parityX g a) b, l) :: v) +
      ((originalPrismWordAdjacentSlots31 ((b, l) :: v)).map
        (originalPrismWordAdjacentValue31 D (fun u => F ((parityX g a, j) :: u)))).sum := by
  calc
    _ = originalPrismWordAdjacentValue31 D F ⟨[], a, j, b, l, v⟩ +
        (((originalPrismWordAdjacentSlots31 ((b, l) :: v)).map
          (OriginalPrismWordAdjacentSlot31.prepend a j)).map (originalPrismWordAdjacentValue31 D F)).sum := rfl
    _ = originalPrismWordAdjacentValue31 D F ⟨[], a, j, b, l, v⟩ +
        ((originalPrismWordAdjacentSlots31 ((b, l) :: v)).map
          ((originalPrismWordAdjacentValue31 D F) ∘ (OriginalPrismWordAdjacentSlot31.prepend a j))).sum := by
      rw [List.map_map]
    _ = _ := rfl

theorem originalPrismWordConstantMerges_adjacentSum31 (D : RawDG k g)
    (F : Path k A → L k A) (w : Path k A) :
    originalPrismWordConstantMerges31 D F w =
      ((originalPrismWordAdjacentSlots31 w).map (originalPrismWordAdjacentValue31 D F)).sum := by
  induction w generalizing F with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨a, j⟩
    cases w with
    | nil =>
      change (0 : L k A) + 0 = 0
      exact add_zero _
    | cons y v =>
      rcases y with ⟨b, l⟩
      let G (u : Path k A) := F ((parityX g a, j) :: u)
      calc
        _ = F ((D.mul (parityX g a) b, l) :: v) +
            originalPrismWordConstantMerges31 D G ((b, l) :: v) := rfl
        _ = F ((D.mul (parityX g a) b, l) :: v) +
            ((originalPrismWordAdjacentSlots31 ((b, l) :: v)).map (originalPrismWordAdjacentValue31 D G)).sum :=
          congrArg (fun y : L k A => F ((D.mul (parityX g a) b, l) :: v) + y) (ih G)
        _ = _ := (originalPrismWordAdjacentSum_cons_cons31 D F a b j l v).symm

#print axioms originalPrismWordAdjacentValue31
#print axioms originalPrismWordConstantMerges_adjacentSum31

end HigherReconstruction.Characteristic.DiagonalBar.Prism
