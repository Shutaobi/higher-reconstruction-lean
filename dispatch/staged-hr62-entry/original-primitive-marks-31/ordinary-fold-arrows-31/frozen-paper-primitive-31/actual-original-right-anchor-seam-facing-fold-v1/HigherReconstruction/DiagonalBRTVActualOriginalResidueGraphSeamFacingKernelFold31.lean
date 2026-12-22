import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamFacingFold31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeadingAnchorFrontKernel31

/-! The actual initial prefix is empty, and its first left
entry is the true original leading face. Here only the
literal right kernel kills this entry. The result is the
original terminal/following value at the actual final anchor. -/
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

theorem originalResidueGraphSeamFaceFirstGrade31 (V : Table.Walk (LC) () ())
    (U : Table.Walk (D) Y (K₀)) :
    (Table.Walk.nil (L:=(G)) (Sum.inl ())).deg+V.deg+U.deg+r =
      (originalResidueGraphAnchorRightRemainder31 S V U).deg+r := by
  rw [deg_nil,zero_add,originalResidueGraphAnchorRightRemainder31,deg_map,deg_append,deg_map]

def originalResidueGraphSeamFacingLead31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    ((G).hom (.inr Y) (.inl ())).X ((originalResidueGraphAnchorRightRemainder31 S V U).deg+r) :=
  twist (r-1) (originalResidueGraphLeadingSeamFront31 S f (originalResidueGraphAnchorRightRemainder31 S V U))

def originalResidueGraphSeamFacingSum31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    ((G).hom (.inr Y) (.inl ())).X ((originalResidueGraphAnchorRightRemainder31 S V U).deg+r) :=
  let P := Table.Walk.nil (L:=(G)) (Sum.inl ())
  let h := originalResidueGraphSeamFaceFirstGrade31 S (r:=r) V U
  let T := originalResidueGraphSeamFaceTailRows31 S f V P U h
  (((originalResidueGraphSeamFacingLead31 S f V U,T.1)::T.2).map (fun z => z.1+z.2)).sum

def originalResidueGraphSeamFacingEnd31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    ((G).hom (.inr Y) (.inl ())).X ((originalResidueGraphAnchorRightRemainder31 S V U).deg+r) :=
  let P := Table.Walk.nil (L:=(G)) (Sum.inl ())
  let h := originalResidueGraphSeamFaceFirstGrade31 S (r:=r) V U
  originalResidueGraphLastAnchorSignedFollowing31 S f (originalResidueGraphLeftAnchorEndPrefix31 S V P) U
    (originalResidueGraphSeamFaceEndPrefix_grade31 S V P U h)

theorem originalResidueGraphSeamFacingSum_lead_end31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    originalResidueGraphSeamFacingSum31 S f V U =
      originalResidueGraphSeamFacingLead31 S f V U + originalResidueGraphSeamFacingEnd31 S f V U :=
  originalResidueGraphSeamFacingFold31 S f V (Table.Walk.nil (L:=(G)) (Sum.inl ())) U
    (originalResidueGraphSeamFaceFirstGrade31 S (r:=r) V U) (originalResidueGraphSeamFacingLead31 S f V U)

theorem originalResidueGraphSeamFacingSum_rightKernel31 (f : multilinearTerms31 (G) r)
    (hf : actualWalkPull31.{u,u,u+1,u+1} (Hoch.right_total (F)) r f=0)
    (V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀)) :
    originalResidueGraphSeamFacingSum31 S (rawCoeff31 f.val) V U =
      originalResidueGraphSeamFacingEnd31 S (rawCoeff31 f.val) V U := by
  have e : originalResidueGraphSeamFacingLead31 S (rawCoeff31 f.val) V U=0 :=
    originalResidueGraphFirstAnchorFront_rightKernel_zero31 S f hf V U
  rw [originalResidueGraphSeamFacingSum_lead_end31,e,zero_add]

#print axioms originalResidueGraphSeamFacingSum_lead_end31
#print axioms originalResidueGraphSeamFacingSum_rightKernel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
