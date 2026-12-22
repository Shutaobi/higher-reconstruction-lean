import HigherReconstruction.HHBarCharPrismOriginalRawSlotEnumeration31
import HigherReconstruction.HHBarCharPrismOriginalWordParitySlotLinear31
import HigherReconstruction.HHBarCharProbes

/-! Enumerate only the original replacement slots. The constant merge
row is left in its literal recursive form; the pure shear row has no
merge contribution. The continuation is the frozen parityX one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

variable {g : A → ℤ} {D : RawDG k g}

def originalPrismWordReplacementValue31 (W : Odd D) (s i : Bool) (F : Path k A → L k A)
    (u : OriginalPrismWordSlot31 k A) : L k A :=
  -F (originalPrismWordSignedPrefix31 g u.pre ++
    (((if s then W.shear (stop i u.pre) u.sourceTag u.arrow else D.d u.arrow), u.sourceTag) :: u.post))

private def originalPrismWordConstantMergeHead31 (D : RawDG k g) (F : Path k A → L k A)
    (a : L k A) : Path k A → L k A
  | [] => 0
  | (b, l) :: v => F ((D.mul (parityX g a) b, l) :: v)

def originalPrismWordConstantMerges31 (D : RawDG k g) (F : Path k A → L k A) :
    Path k A → L k A
  | [] => 0
  | (a, j) :: w =>
    originalPrismWordConstantMergeHead31 D F a w +
      originalPrismWordConstantMerges31 D (fun v => F ((parityX g a, j) :: v)) w

private theorem originalPrismWordReplacementSum_cons31
    (W : Odd D) (s i j : Bool) (F : Path k A → L k A) (a : L k A) (w : Path k A) :
    ((originalPrismWordSlots31 ((a, j) :: w)).map (originalPrismWordReplacementValue31 W s i F)).sum =
      -F (((if s then W.shear i j a else D.d a), j) :: w) +
      ((originalPrismWordSlots31 w).map
        (originalPrismWordReplacementValue31 W s j (fun v => F ((parityX g a, j) :: v)))).sum := by
  calc
    _ = originalPrismWordReplacementValue31 W s i F ⟨[], a, j, w⟩ +
        (((originalPrismWordSlots31 w).map (OriginalPrismWordSlot31.prepend a j)).map
          (originalPrismWordReplacementValue31 W s i F)).sum := rfl
    _ = originalPrismWordReplacementValue31 W s i F ⟨[], a, j, w⟩ +
        ((originalPrismWordSlots31 w).map
          ((originalPrismWordReplacementValue31 W s i F) ∘ (OriginalPrismWordSlot31.prepend a j))).sum := by
      rw [List.map_map]
    _ = _ := rfl

theorem originalPrismWord_inside_slotSum31 (W : Odd D) (s i : Bool)
    (F : Path k A → L k A) (w : Path k A) :
    inside W s i F w =
      ((originalPrismWordSlots31 w).map (originalPrismWordReplacementValue31 W s i F)).sum +
      (if s then 0 else originalPrismWordConstantMerges31 D F w) := by
  induction w generalizing i F with
  | nil =>
    have hZero : (if s then 0 else originalPrismWordConstantMerges31 D F []) = (0 : L k A) := by
      cases s <;> rfl
    change (0 : L k A) = 0 + (if s then 0 else originalPrismWordConstantMerges31 D F [])
    rw [hZero, add_zero]
  | cons x w ih =>
    rcases x with ⟨a, j⟩
    let G (v : Path k A) := F ((parityX g a, j) :: v)
    have hHead : inside W s i F ((a, j) :: w) =
        -F (((if s then W.shear i j a else D.d a), j) :: w) +
        (if s then 0 else originalPrismWordConstantMergeHead31 D F a w) +
        inside W s j G w := by
      cases s with
      | true => exact inside_cons W true i j F a w
      | false =>
        cases w with
        | nil => exact inside_cons W false i j F a []
        | cons y v =>
          rcases y with ⟨b, l⟩
          exact inside_cons W false i j F a ((b, l) :: v)
    have hRow :
        ((originalPrismWordSlots31 ((a, j) :: w)).map
          (originalPrismWordReplacementValue31 W s i F)).sum =
        -F (((if s then W.shear i j a else D.d a), j) :: w) +
        ((originalPrismWordSlots31 w).map (originalPrismWordReplacementValue31 W s j G)).sum :=
      originalPrismWordReplacementSum_cons31 W s i j F a w
    have hMerge : (if s then 0 else originalPrismWordConstantMerges31 D F ((a, j) :: w)) =
        (if s then 0 else originalPrismWordConstantMergeHead31 D F a w) +
        (if s then 0 else originalPrismWordConstantMerges31 D G w) := by
      cases s with
      | false => rfl
      | true => exact (zero_add (0 : L k A)).symm
    rw [hHead, ih j G, hRow, hMerge]
    abel

theorem originalPrismWord_inside_true_slotSum31 (W : Odd D) (i : Bool)
    (F : Path k A → L k A) (w : Path k A) :
    inside W true i F w =
      ((originalPrismWordSlots31 w).map (originalPrismWordReplacementValue31 W true i F)).sum := by
  have h := originalPrismWord_inside_slotSum31 W true i F w
  change inside W true i F w =
    ((originalPrismWordSlots31 w).map (originalPrismWordReplacementValue31 W true i F)).sum + 0 at h
  exact h.trans (add_zero _)

#print axioms originalPrismWordReplacementValue31
#print axioms originalPrismWordConstantMerges31
#print axioms originalPrismWord_inside_slotSum31
#print axioms originalPrismWord_inside_true_slotSum31

end HigherReconstruction.Characteristic.DiagonalBar.Prism
