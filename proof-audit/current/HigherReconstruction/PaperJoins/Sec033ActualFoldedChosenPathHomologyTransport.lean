import HigherReconstruction.PaperJoins.Sec033ActualStrictPeriodDGZigzagFoldsSameParityMaps

/-! A chosen concrete folded zigzag and its literal homology transport.
These are not choices of a comparison of the minimal models: every
arrow is one of the original strict folded DG arrows. The two class
relations use only the actual even/odd folded differential. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA
universe u v
variable {k : Type u} [Field k]
set_option maxHeartbeats 650000

inductive ActualFoldedPath33 : ActualPeriodMarkedObject33.{u,v} k →
    ActualPeriodMarkedObject33.{u,v} k → Type (max u (v+1))
  | right {X Y} (F : ActualFoldedDGArrow33 X Y) : ActualFoldedPath33 X Y
  | symm {X Y} (z : ActualFoldedPath33 X Y) : ActualFoldedPath33 Y X
  | trans {X Y Z} (z : ActualFoldedPath33 X Y) (z' : ActualFoldedPath33 Y Z) :
      ActualFoldedPath33 X Z

variable {X Y : ActualPeriodMarkedObject33.{u,v} k}

theorem actualFoldedChosenPath33 (z : ActualPeriodMarkedZigzag33 X Y) :
    Nonempty (ActualFoldedPath33 X Y) := by
  induction z with
  | right F => exact ⟨.right F.folded⟩
  | symm _ ih => obtain ⟨f⟩:=ih; exact ⟨.symm f⟩
  | trans _ _ ih jh => obtain ⟨f⟩:=ih; obtain ⟨g⟩:=jh; exact ⟨.trans f g⟩

/-- The displayed representatives of the *same* induced H^0 map. -/
inductive ActualFoldedPathHZero33 :
    {X Y : ActualPeriodMarkedObject33.{u,v} k} → ActualFoldedPath33 X Y →
    X.algebra.c.X 0 → Y.algebra.c.X 0 → Prop
  | right {X Y} (F : ActualFoldedDGArrow33 X Y) (x : X.algebra.c.X 0) (y : Y.algebra.c.X 0)
      (hx : X.chosen.period.evenDiff x=0) (hy : Y.chosen.period.evenDiff y=0)
      (w : Y.algebra.c.X 1) (h : (show Y.algebra.c.X 0 from F.app false x)+Y.chosen.period.oddDiff w=y) :
      ActualFoldedPathHZero33 (.right F) x y
  | symm {X Y} {z : ActualFoldedPath33 X Y} {x y}
      (h : ActualFoldedPathHZero33 z x y) : ActualFoldedPathHZero33 (.symm z) y x
  | trans {X Y Z} {z : ActualFoldedPath33 X Y} {z' : ActualFoldedPath33 Y Z} {x y t}
      (h : ActualFoldedPathHZero33 z x y) (h' : ActualFoldedPathHZero33 z' y t) :
      ActualFoldedPathHZero33 (.trans z z') x t

/-- The displayed representatives of the *same* induced H^1 map. -/
inductive ActualFoldedPathHOne33 :
    {X Y : ActualPeriodMarkedObject33.{u,v} k} → ActualFoldedPath33 X Y →
    X.algebra.c.X 1 → Y.algebra.c.X 1 → Prop
  | right {X Y} (F : ActualFoldedDGArrow33 X Y) (x : X.algebra.c.X 1) (y : Y.algebra.c.X 1)
      (hx : X.chosen.period.oddDiff x=0) (hy : Y.chosen.period.oddDiff y=0)
      (w : Y.algebra.c.X 0) (h : (show Y.algebra.c.X 1 from F.app true x)+Y.chosen.period.evenDiff w=y) :
      ActualFoldedPathHOne33 (.right F) x y
  | symm {X Y} {z : ActualFoldedPath33 X Y} {x y}
      (h : ActualFoldedPathHOne33 z x y) : ActualFoldedPathHOne33 (.symm z) y x
  | trans {X Y Z} {z : ActualFoldedPath33 X Y} {z' : ActualFoldedPath33 Y Z} {x y t}
      (h : ActualFoldedPathHOne33 z x y) (h' : ActualFoldedPathHOne33 z' y t) :
      ActualFoldedPathHOne33 (.trans z z') x t

#print axioms actualFoldedChosenPath33
#print axioms ActualFoldedPathHZero33
#print axioms ActualFoldedPathHOne33
end HigherReconstruction.DiagonalDGA
