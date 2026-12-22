import HigherReconstruction.HHBarCharPath

/-! All positions in the original tagged path, in its original order.
A slot is a literal cut, not a fabricated generator or a chosen value
for the cochain on another word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

structure OriginalPrismWordSlot31 (k A : Type*) [Field k] where
  pre : Path k A
  arrow : L k A
  sourceTag : Bool
  post : Path k A

def OriginalPrismWordSlot31.rebuild (u : OriginalPrismWordSlot31 k A) : Path k A :=
  u.pre ++ ((u.arrow, u.sourceTag) :: u.post)

def OriginalPrismWordSlot31.prepend (a : L k A) (j : Bool) (u : OriginalPrismWordSlot31 k A) :
    OriginalPrismWordSlot31 k A :=
  { u with pre := (a, j) :: u.pre }

def originalPrismWordSlots31 : Path k A → List (OriginalPrismWordSlot31 k A)
  | [] => []
  | (a, j) :: w =>
    ⟨[], a, j, w⟩ :: (originalPrismWordSlots31 w).map (OriginalPrismWordSlot31.prepend a j)

theorem originalPrismWordSlots_length31 (w : Path k A) :
    (originalPrismWordSlots31 w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨a, j⟩
    simp only [originalPrismWordSlots31, List.length_cons, List.length_map, ih]

theorem originalPrismWordSlots_rebuild31 {w : Path k A} {u : OriginalPrismWordSlot31 k A}
    (hu : u ∈ originalPrismWordSlots31 w) : u.rebuild = w := by
  induction w generalizing u with
  | nil => simp [originalPrismWordSlots31] at hu
  | cons x w ih =>
    rcases x with ⟨a, j⟩
    rw [originalPrismWordSlots31, List.mem_cons] at hu
    rcases hu with h | h
    · subst u
      rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact congrArg (List.cons (a, j)) (ih hv)

theorem originalPrismWordSlots_mem31 (pre post : Path k A) (a : L k A) (j : Bool) :
    (⟨pre, a, j, post⟩ : OriginalPrismWordSlot31 k A) ∈
      originalPrismWordSlots31 (pre ++ ((a, j) :: post)) := by
  induction pre with
  | nil =>
    exact List.Mem.head _
  | cons x pre ih =>
    rcases x with ⟨b, l⟩
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨pre, a, j, post⟩, ih, rfl⟩)

#print axioms originalPrismWordSlots31
#print axioms originalPrismWordSlots_length31
#print axioms originalPrismWordSlots_rebuild31
#print axioms originalPrismWordSlots_mem31

end HigherReconstruction.Characteristic.DiagonalBar.Prism
