import HigherReconstruction.DiagonalBRTVLiteralCOSCornerTotal21

/-! Read the actual target differential on its own finite-support total
algebra. The two-tag product formula uses only that target's graded
Leibniz law; it is not a chain comparison with the normalized source. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open scoped DirectSum
variable {k : Type} [Field k] (Y : DiagonalDGA.Algebra k)

def cornerTotalDifferential21 : CornerTotal21 Y →ₗ[k] CornerTotal21 Y :=
  DirectSum.toModule k ℤ (CornerTotal21 Y) (fun p => (cornerTag21 Y (p+1)).comp (Y.c.d p))

theorem cornerTotalDifferential_tag21 (p : ℤ) (x : Y.c.X p) :
    cornerTotalDifferential21 Y (cornerTag21 Y p x) =
      cornerTag21 Y (p+1) (Y.c.d p x) := by
  change (DirectSum.toModule k ℤ (CornerTotal21 Y)
    (fun q => (cornerTag21 Y (q+1)).comp (Y.c.d q))) (DirectSum.lof k ℤ Y.c.X p x) =
      ((cornerTag21 Y (p+1)).comp (Y.c.d p)) x
  rw [DirectSum.toModule_lof]

theorem cornerTotalDifferential_tag_mul21 {p q n : ℤ} (e : p+q=n)
    (x : Y.c.X p) (y : Y.c.X q) :
    cornerTotalDifferential21 Y (cornerTag21 Y p x * cornerTag21 Y q y) =
      cornerTag21 Y (p+1) (Y.c.d p x) * cornerTag21 Y q y +
      DiagonalWeights.twist p (cornerTag21 Y p x * cornerTag21 Y (q+1) (Y.c.d q y)) := by
  let eL : p+1+q=n+1 := by omega
  let eR : p+(q+1)=n+1 := by omega
  let a := Y.m eL (Y.c.d p x) y
  let b := Y.m eR x (Y.c.d q y)
  let t := cornerTag21 Y (n+1)
  have hd : Y.c.d n (Y.m e x y) = a+DiagonalWeights.twist p b :=
    Y.leibniz e x y
  calc
    _ = t (Y.c.d n (Y.m e x y)) :=
      (congrArg (cornerTotalDifferential21 Y) (cornerTag_mul21 Y e x y)).trans
        (cornerTotalDifferential_tag21 Y n (Y.m e x y))
    _ = t (a+DiagonalWeights.twist p b) := congrArg t hd
    _ = t a+DiagonalWeights.twist p (t b) :=
      (map_add t a (DiagonalWeights.twist p b)).trans
        (congrArg (fun z : CornerTotal21 Y => t a+z) (DiagonalWeights.twist_map t p b))
    _ = _ := congrArg₂ (fun v w : CornerTotal21 Y => v+DiagonalWeights.twist p w)
      (cornerTag_mul21 Y eL (Y.c.d p x) y).symm (cornerTag_mul21 Y eR x (Y.c.d q y)).symm

#print axioms cornerTotalDifferential_tag21
#print axioms cornerTotalDifferential_tag_mul21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
