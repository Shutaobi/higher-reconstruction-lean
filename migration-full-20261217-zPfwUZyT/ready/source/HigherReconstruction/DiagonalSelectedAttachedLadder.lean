import HigherReconstruction.DiagonalSelectedConeAttachment
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] {B C : Type u} {A : Type w} {N : ℕ}

/-- The cone filtration keeps the original matrix, active slot numbers,
sorted list, and same rectifier. Each attaching map comes from its own
literal off-diagonal suffix, rather than an arbitrary cone on these endpoints. -/
inductive AttachedLadder (Z : Rectifier k B C) (M : Category.{u,u,v} k)
    (gen : M.Obj) (slot : Fin N → M.Obj) (δ : Mat k A N) :
    List (Fin N) → M.Obj → Prop
  | empty {W} (hw : M.dg.GrSplit W gen 0) : AttachedLadder Z M gen slot δ [] W
  | head {j : Fin N} {js : List (Fin N)} {Tail Shift Obj : M.Obj} {n : ℤ}
      (tail : AttachedLadder Z M gen slot δ js Tail)
      (base : M.dg.GrSplit (slot j) gen n)
      (s : M.dg.GrSplit Shift Tail (-1))
      (arrow : AttachedRow Z M Shift (slot j) Obj δ j js) :
      AttachedLadder Z M gen slot δ (j::js) Obj

theorem AttachedLadder.ordered {Z : Rectifier k B C} {M : Category.{u,u,v} k}
    {gen W : M.Obj} {slot : Fin N → M.Obj} {δ : Mat k A N} {js : List (Fin N)}
    (R : AttachedLadder Z M gen slot δ js W) : OrderedCells M gen (js.map slot) W := by
  induction R with
  | empty h => exact .empty h
  | head _ base s arrow ih => exact .cell ih base s arrow.cone

theorem AttachedLadder.hull {Z : Rectifier k B C} {M : Category.{u,u,v} k}
    {gen W : M.Obj} {slot : Fin N → M.Obj} {δ : Mat k A N} {js : List (Fin N)}
    (R : AttachedLadder Z M gen slot δ js W) : M.dg.Hull gen W := R.ordered.hull

#print axioms AttachedLadder.ordered
#print axioms AttachedLadder.hull
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
