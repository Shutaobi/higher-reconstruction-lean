import HigherReconstruction.HHBarCharPath

/-! The actual adjacent positions of the frozen target-first tagged
word. No coordinates, signs or labels are replaced by a new model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

structure OriginalPrismWordAdjacentSlot31 (k A : Type*) [Field k] where
  pre : Path k A
  left : L k A
  middleTag : Bool
  right : L k A
  sourceTag : Bool
  post : Path k A

def OriginalPrismWordAdjacentSlot31.rebuild (u : OriginalPrismWordAdjacentSlot31 k A) : Path k A :=
  u.pre ++ ((u.left, u.middleTag) :: (u.right, u.sourceTag) :: u.post)

def OriginalPrismWordAdjacentSlot31.prepend (a : L k A) (j : Bool)
    (u : OriginalPrismWordAdjacentSlot31 k A) : OriginalPrismWordAdjacentSlot31 k A :=
  { u with pre := (a, j) :: u.pre }

private def originalPrismWordAdjacentHead31 (a : L k A) (j : Bool) :
    Path k A → List (OriginalPrismWordAdjacentSlot31 k A)
  | [] => []
  | (b, l) :: v => [⟨[], a, j, b, l, v⟩]

def originalPrismWordAdjacentSlots31 : Path k A → List (OriginalPrismWordAdjacentSlot31 k A)
  | [] => []
  | (a, j) :: w =>
    originalPrismWordAdjacentHead31 a j w ++
      (originalPrismWordAdjacentSlots31 w).map (OriginalPrismWordAdjacentSlot31.prepend a j)

theorem originalPrismWordAdjacentSlots_length31 (w : Path k A) :
    (originalPrismWordAdjacentSlots31 w).length = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨a, j⟩
    cases w with
    | nil => rfl
    | cons y v =>
      rcases y with ⟨b, l⟩
      change ((originalPrismWordAdjacentSlots31 ((b, l) :: v)).map
        (OriginalPrismWordAdjacentSlot31.prepend a j)).length + 1 = v.length + 1 + 1 - 1
      calc
        _ = (originalPrismWordAdjacentSlots31 ((b, l) :: v)).length + 1 := by rw [List.length_map]
        _ = (((b, l) :: v : Path k A).length - 1) + 1 := congrArg (fun n : ℕ => n + 1) ih
        _ = _ := by
          change (v.length + 1 - 1) + 1 = v.length + 1 + 1 - 1
          omega

theorem originalPrismWordAdjacentSlots_rebuild31
    {w : Path k A} {u : OriginalPrismWordAdjacentSlot31 k A}
    (hu : u ∈ originalPrismWordAdjacentSlots31 w) : u.rebuild = w := by
  induction w generalizing u with
  | nil => simp [originalPrismWordAdjacentSlots31] at hu
  | cons x w ih =>
    rcases x with ⟨a, j⟩
    rw [originalPrismWordAdjacentSlots31, List.mem_append] at hu
    rcases hu with h | h
    · cases w with
      | nil => simp [originalPrismWordAdjacentHead31] at h
      | cons y v =>
        rcases y with ⟨b, l⟩
        have hU : u = ⟨[], a, j, b, l, v⟩ := by
          simpa only [originalPrismWordAdjacentHead31, List.mem_singleton] using h
        subst u
        rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact congrArg (List.cons (a, j)) (ih hv)

theorem originalPrismWordAdjacentSlots_mem31 (pre post : Path k A)
    (a b : L k A) (j l : Bool) :
    (⟨pre, a, j, b, l, post⟩ : OriginalPrismWordAdjacentSlot31 k A) ∈
      originalPrismWordAdjacentSlots31 (pre ++ ((a, j) :: (b, l) :: post)) := by
  induction pre with
  | nil =>
    change (⟨[], a, j, b, l, post⟩ : OriginalPrismWordAdjacentSlot31 k A) ∈
      originalPrismWordAdjacentHead31 a j ((b, l) :: post) ++
      (originalPrismWordAdjacentSlots31 ((b, l) :: post)).map (OriginalPrismWordAdjacentSlot31.prepend a j)
    exact List.mem_append.mpr (Or.inl (List.Mem.head _))
  | cons x pre ih =>
    rcases x with ⟨c, m⟩
    rw [List.cons_append, originalPrismWordAdjacentSlots31, List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨⟨pre, a, j, b, l, post⟩, ih, rfl⟩)

#print axioms originalPrismWordAdjacentSlots31
#print axioms originalPrismWordAdjacentSlots_length31
#print axioms originalPrismWordAdjacentSlots_rebuild31
#print axioms originalPrismWordAdjacentSlots_mem31

end HigherReconstruction.Characteristic.DiagonalBar.Prism
