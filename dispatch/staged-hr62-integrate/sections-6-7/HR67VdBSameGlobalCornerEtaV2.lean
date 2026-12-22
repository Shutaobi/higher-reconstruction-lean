import HigherReconstruction.HR67VdBActualForwardReverseTensorWord

/-! The opposite-corner perfect pairings used by the chosen first frame
are obtained from one same-source duality, without choosing new pairings.
The left and right actions on the global dual are interchanged explicitly.
This does not construct or compare the normalized differential. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical

universe u
variable {k I X Y : Type u} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (LX RX : (I → k) →ₐ[k] Module.End k X)
  (LY RY : (I → k) →ₐ[k] Module.End k Y)

private theorem vdBChosenCornerCut_self
    (L R : (I → k) →ₐ[k] Module.End k X)
    (comm : ∀ s t : I → k, Commute (L s) (R t))
    (i j : I) (x : vdBChosenCorner L R i j) :
    vdBChosenCornerCut L R i j x.val = x := by
  apply Subtype.ext
  change vdBCornerProjection L R i j x.val = x.val
  simpa using vdBChosenCorner_project L R comm i j i j x

variable (theta : Y ≃ₗ[k] (X →ₗ[k] k))

private theorem vdBSameGlobalEta_projection
    (leftDual : ∀ (s : I → k) (y : Y) (x : X), theta (LY s y) x = theta y (RX s x))
    (rightDual : ∀ (s : I → k) (y : Y) (x : X), theta (RY s y) x = theta y (LX s x))
    (i j : I) (y : Y) (x : X) :
    theta (vdBCornerProjection LY RY j i y) x =
      theta y (vdBCornerProjection LX RX i j x) := by
  change theta (LY (vdBSplitVertex k j) (RY (vdBSplitVertex k i) y)) x =
    theta y (LX (vdBSplitVertex k i) (RX (vdBSplitVertex k j) x))
  exact (leftDual _ _ _).trans (rightDual _ _ _)

/-- Restriction of the same normalized source duality to opposite corners.
The explicit inverse extends a functional by the forward corner projection,
applies the given inverse duality, and takes the opposite corner. -/
def vdBChosenSameGlobalCornerEta
    (commX : ∀ s t : I → k, Commute (LX s) (RX t))
    (commY : ∀ s t : I → k, Commute (LY s) (RY t))
    (leftDual : ∀ (s : I → k) (y : Y) (x : X), theta (LY s y) x = theta y (RX s x))
    (rightDual : ∀ (s : I → k) (y : Y) (x : X), theta (RY s y) x = theta y (LX s x))
    (i j : I) :
    VdBActualReverseCorners LY RY i j ≃ₗ[k] (VdBActualForwardCorners LX RX i j →ₗ[k] k) where
  toFun y := (theta y.val).comp (vdBChosenCorner LX RX i j).subtype
  invFun f := vdBChosenCornerCut LY RY j i (theta.symm (f.comp (vdBChosenCornerCut LX RX i j)))
  left_inv y := by
    have hy : vdBCornerProjection LY RY j i y.val = y.val := by
      simpa using vdBChosenCorner_project LY RY commY j i j i y
    have hyRead :
        ((theta y.val).comp (vdBChosenCorner LX RX i j).subtype).comp
            (vdBChosenCornerCut LX RX i j) = theta y.val := by
      apply LinearMap.ext
      intro x
      change theta y.val (vdBCornerProjection LX RX i j x) = theta y.val x
      exact (vdBSameGlobalEta_projection LX RX LY RY theta leftDual rightDual i j y.val x).symm.trans
        (congrArg (fun v : Y => theta v x) hy)
    change vdBChosenCornerCut LY RY j i (theta.symm
      (((theta y.val).comp (vdBChosenCorner LX RX i j).subtype).comp
        (vdBChosenCornerCut LX RX i j))) = y
    rw [hyRead, LinearEquiv.symm_apply_apply]
    exact vdBChosenCornerCut_self LY RY commY j i y
  right_inv f := by
    apply LinearMap.ext
    intro x
    let g : X →ₗ[k] k := f.comp (vdBChosenCornerCut LX RX i j)
    change theta (vdBCornerProjection LY RY j i (theta.symm g)) x.val = f x
    rw [vdBSameGlobalEta_projection LX RX LY RY theta leftDual rightDual i j,
      LinearEquiv.apply_symm_apply]
    have hx : vdBCornerProjection LX RX i j x.val = x.val := by
      simpa using vdBChosenCorner_project LX RX commX i j i j x
    calc
      g (vdBCornerProjection LX RX i j x.val) = g x.val := congrArg g hx
      _ = f x := congrArg f (vdBChosenCornerCut_self LX RX commX i j x)
  map_add' y z := by
    apply LinearMap.ext
    intro x
    change theta (y.val + z.val) x.val = theta y.val x.val + theta z.val x.val
    exact congrArg (fun h : X →ₗ[k] k => h x.val) (map_add theta y.val z.val)
  map_smul' c y := by
    apply LinearMap.ext
    intro x
    change theta (c • y.val) x.val = c • theta y.val x.val
    exact congrArg (fun h : X →ₗ[k] k => h x.val) (map_smul theta c y.val)

theorem vdBActualReverseLetterTest_sameGlobalEta
    (commX : ∀ s t : I → k, Commute (LX s) (RX t))
    (commY : ∀ s t : I → k, Commute (LY s) (RY t))
    (leftDual : ∀ (s : I → k) (y : Y) (x : X), theta (LY s y) x = theta y (RX s x))
    (rightDual : ∀ (s : I → k) (y : Y) (x : X), theta (RY s y) x = theta y (LX s x))
    {B : I → I → Type u}
    (basis : ∀ i j, Module.Basis (B i j) k (VdBActualForwardCorners LX RX i j))
    (i j : I) (a : B i j) (y : Y) :
    vdBActualReverseLetterTest LX RX LY RY basis
      (vdBChosenSameGlobalCornerEta LX RX LY RY theta commX commY leftDual rightDual)
      i j a y = theta y (basis i j a).val := by
  change theta (vdBCornerProjection LY RY j i y) (basis i j a).val =
    theta y (basis i j a).val
  rw [vdBSameGlobalEta_projection LX RX LY RY theta leftDual rightDual i j]
  have h : vdBCornerProjection LX RX i j (basis i j a).val = (basis i j a).val := by
    simpa using vdBChosenCorner_project LX RX commX i j i j (basis i j a)
  rw [h]

#print axioms vdBChosenSameGlobalCornerEta
#print axioms vdBActualReverseLetterTest_sameGlobalEta
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
