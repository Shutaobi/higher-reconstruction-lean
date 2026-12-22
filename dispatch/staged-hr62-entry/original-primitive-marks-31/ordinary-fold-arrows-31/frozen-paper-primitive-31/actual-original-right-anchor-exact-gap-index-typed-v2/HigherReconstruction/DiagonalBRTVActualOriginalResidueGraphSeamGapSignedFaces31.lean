import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorAdjacentFollowing31

/-! Actual signed values of the two seam-facing slots at a gap.
The first projection is the later anchor's left binary row;
the second is the earlier anchor's right binary row. Their
canonical words and products are those of the original table. -/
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
local notation "D" => S.supported.dg

theorem originalResidueGraphSeamGapGrade31
    (a : ((D).hom (K₀) (K₀)).X p) (V : Table.Walk (LC) () ())
    (P : Table.Walk (G) (.inl ()) (.inl ())) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=p)
      (show ((LC).hom () ()).X p from a) V).deg+U.deg+r=n) :
    P.deg+(p-1+(originalResidueGraphAnchorRightRemainder31 S V U).deg)+r=n := by
  rw [originalResidueGraphAnchorRightRemainder31,deg_map,deg_append,deg_map]
  rw [deg_cons] at h
  omega

def originalResidueGraphSeamGapAtUnit31 (f : TermsAt (G) r)
    (a : ((D).hom (K₀) (K₀)).X p) (V : Table.Walk (LC) () ())
    (P : Table.Walk (G) (.inl ()) (.inl ())) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(Table.Walk.cons (L:=(LC)) (x:=()) (y:=()) (z:=()) (p:=p)
      (show ((LC).hom () ()).X p from a) V).deg+U.deg+r=n) :
    ((G).hom (.inr Y) (.inl ())).X n × ((G).hom (.inr Y) (.inl ())).X n :=
  let W := originalResidueGraphAnchorRightRemainder31 S V U
  let hW := originalResidueGraphSeamGapGrade31 S a V P U h
  let Q := originalResidueGraphAdvanceLeftAnchor31 S P (s:=()) (t:=()) a
  (twist (Q.deg+r-1) (originalResidueGraphLaterAnchorFollowingRows31 S f P a W hW).1.sum,
    twist (P.deg+r-1) (originalResidueGraphEarlierAnchorFollowingRows31 S f P a W hW).1.sum)

def originalResidueGraphSeamGapSignedFaces31 (f : TermsAt (G) r)
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(Table.Walk.cons (p:=p) a V).deg+U.deg+r=n) :
    ((G).hom (.inr Y) (.inl ())).X n × ((G).hom (.inr Y) (.inl ())).X n := by
  cases s
  cases t
  exact originalResidueGraphSeamGapAtUnit31 S f a V P U h

theorem originalResidueGraphSeamGapSignedFaces_sum_zero31 (f : TermsAt (G) r)
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(Table.Walk.cons (p:=p) a V).deg+U.deg+r=n) :
    (originalResidueGraphSeamGapSignedFaces31 S f a V P U h).1 +
      (originalResidueGraphSeamGapSignedFaces31 S f a V P U h).2 = 0 := by
  cases s
  cases t
  exact originalResidueGraphAdjacentAnchorFollowingRows_cancel31 S f P a V U
    (originalResidueGraphSeamGapGrade31 S a V P U h)

theorem nativeSeamFaceSignFromDifferential31 {A : Type*} [AddCommGroup A] (i : ℤ) (x : A) :
    twist (i+1) (-x)=twist i x := by
  rw [twist_succ]
  by_cases h : i%2=0 <;> simp [twist,h]

#print axioms originalResidueGraphSeamGapAtUnit31
#print axioms originalResidueGraphSeamGapSignedFaces_sum_zero31
#print axioms nativeSeamFaceSignFromDifferential31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
