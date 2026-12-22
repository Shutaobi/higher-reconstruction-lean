import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorNeighbors31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphAdjacentSeamAnchorCancel31
import HigherReconstruction.DiagonalWalkMappedFollowingRows31

/-! Exact following rows immediately after the fixed prefix at
the earlier and later original anchors. Both have an actual
nonempty tail, so they emit one binary row and no terminal row.
The normalization uses the actual advanced prefix of the later one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {Y : S.supported.Obj} {s t : Unit} {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "I" => Table.Graph.left (F)

def originalResidueGraphEarlierAnchorFollowingRows31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : P.deg+(p-1+W.deg)+r=n) :
    List (((G).hom (.inr Y) (.inl ())).X n) × List (((G).hom (.inr Y) (.inl ())).X n) :=
  nativeFollowingFaceRows31 (n:=n) f P (p:=0) (Table.Graph.seam (F) ()).val
    (Table.Walk.cons (p:=p) (show ((G).hom (.inr (K₀)) (.inr (K₀))).X p from a) W)
    (by rw [deg_cons]; omega)

def originalResidueGraphLaterAnchorFollowingRows31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : P.deg+(p-1+W.deg)+r=n) :
    List (((G).hom (.inr Y) (.inl ())).X n) × List (((G).hom (.inr Y) (.inl ())).X n) :=
  nativeFollowingFaceRows31 (n:=n) f P (p:=p) (show ((G).hom (.inl ()) (.inl ())).X p from a)
    (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val W)
    (by rw [deg_cons]; omega)

theorem originalResidueGraphEarlierAnchorFollowingRows_read31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : P.deg+(p-1+W.deg)+r=n) :
    originalResidueGraphEarlierAnchorFollowingRows31 S f P a W h =
      ([originalResidueGraphAdjacentRightCollapseAt31 S f P a W h],[]) := rfl

theorem originalResidueGraphLaterAnchorFollowingRows_read31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : P.deg+(p-1+W.deg)+r=n) :
    originalResidueGraphLaterAnchorFollowingRows31 S f P a W h =
      ([originalResidueGraphAdjacentLeftCollapseAt31 S f P a W h],[]) := rfl

theorem originalResidueGraphAdjacentAnchorFollowingRows_cancel31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (V : Table.Walk (LC) () ()) (U : Table.Walk S.supported.dg Y (K₀))
    (h : P.deg+(p-1+(originalResidueGraphAnchorRightRemainder31 S V U).deg)+r=n) :
    let W := originalResidueGraphAnchorRightRemainder31 S V U
    let Q := originalResidueGraphAdvanceLeftAnchor31 S P (s:=()) (t:=()) a
    twist (Q.deg+r-1) (originalResidueGraphLaterAnchorFollowingRows31 S f P a W h).1.sum +
      twist (P.deg+r-1) (originalResidueGraphEarlierAnchorFollowingRows31 S f P a W h).1.sum = 0 := by
  intro W Q
  have eL : (originalResidueGraphLaterAnchorFollowingRows31 S f P a W h).1.sum =
      originalResidueGraphAdjacentLeftCollapseAt31 S f P a W h := by
    simp only [originalResidueGraphLaterAnchorFollowingRows_read31,List.sum_cons,List.sum_nil,add_zero]
  have eR : (originalResidueGraphEarlierAnchorFollowingRows31 S f P a W h).1.sum =
      originalResidueGraphAdjacentRightCollapseAt31 S f P a W h := by
    simp only [originalResidueGraphEarlierAnchorFollowingRows_read31,List.sum_cons,List.sum_nil,add_zero]
  have eQ : Q.deg=P.deg+(p-1) := originalResidueGraphAdvanceLeftAnchor_deg31 S P a
  calc
    _ = twist (Q.deg+r-1) (originalResidueGraphAdjacentLeftCollapseAt31 S f P a W h) +
        twist (P.deg+r-1) (originalResidueGraphAdjacentRightCollapseAt31 S f P a W h) :=
      congrArg₂ (fun x y : ((G).hom (.inr Y) (.inl ())).X n => x+y)
        (congrArg (twist (Q.deg+r-1)) eL) (congrArg (twist (P.deg+r-1)) eR)
    _ = _ := by
      rw [eQ]
      exact originalResidueGraph_adjacent_seam_anchors_cancel31 S f P a W h

#print axioms originalResidueGraphEarlierAnchorFollowingRows_read31
#print axioms originalResidueGraphLaterAnchorFollowingRows_read31
#print axioms originalResidueGraphAdjacentAnchorFollowingRows_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
