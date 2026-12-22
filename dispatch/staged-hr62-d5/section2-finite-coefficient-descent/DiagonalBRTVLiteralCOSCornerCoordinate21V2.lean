import HigherReconstruction.DiagonalBRTVLiteralCOSCornerTotal21

/-! The n-coordinate of the same finite-support target corner is
a left inverse of its nth original tag. No differential or new
grading is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open scoped DirectSum
variable {k : Type} [Field k] (Y : DiagonalDGA.Algebra k)

private def cornerCoordinateAtTag21 (n p : ℤ) : Y.c.X p →ₗ[k] Y.c.X n :=
  if h : p=n then
    cast (congrArg (fun q : ℤ => Y.c.X p →ₗ[k] Y.c.X q) h)
      (LinearMap.id : Y.c.X p →ₗ[k] Y.c.X p)
  else 0

def cornerCoordinate21 (n : ℤ) : CornerTotal21 Y →ₗ[k] Y.c.X n :=
  DirectSum.toModule k ℤ (Y.c.X n) (cornerCoordinateAtTag21 Y n)

theorem cornerCoordinate_tag21 (n : ℤ) (x : Y.c.X n) :
    cornerCoordinate21 Y n (cornerTag21 Y n x) = x := by
  change (DirectSum.toModule k ℤ (Y.c.X n) (cornerCoordinateAtTag21 Y n))
      (DirectSum.lof k ℤ Y.c.X n x) = x
  rw [DirectSum.toModule_lof]
  simp [cornerCoordinateAtTag21]

theorem cornerTag_injective21 (n : ℤ) : Function.Injective (cornerTag21 Y n) := by
  intro x y h
  exact (cornerCoordinate_tag21 Y n x).symm.trans
    ((congrArg (cornerCoordinate21 Y n) h).trans (cornerCoordinate_tag21 Y n y))

#print axioms cornerCoordinate_tag21
#print axioms cornerTag_injective21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
