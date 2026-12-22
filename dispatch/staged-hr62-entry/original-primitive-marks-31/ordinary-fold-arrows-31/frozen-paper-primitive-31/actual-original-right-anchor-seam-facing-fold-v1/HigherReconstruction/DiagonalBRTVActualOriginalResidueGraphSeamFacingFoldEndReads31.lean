import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamFacingKernelFold31

/-! Recover the exact original coefficient at the end of the
seam-facing fold. The two native languages of terminal prefixes
are kept distinct: a mixed b and its right remainder, or
the literal pure-left word with no right letter. -/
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

theorem originalResidueGraphSeamFacingEnd_mixed31 {B : S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (LC) () ())
    (b : ((D).hom B (K₀)).X q) (U : Table.Walk (D) Y B) :
    let P := Table.Walk.nil (L:=(G)) (Sum.inl ())
    let Q := originalResidueGraphLeftAnchorEndPrefix31 S V P
    let U₀ := Table.Walk.cons (p:=q) b U
    let h := originalResidueGraphSeamFaceFirstGrade31 S (r:=r) V U₀
    let hQ := originalResidueGraphSeamFaceEndPrefix_grade31 S V P U₀ h
    let n₀ := (originalResidueGraphAnchorRightRemainder31 S V U₀).deg+r
    originalResidueGraphSeamFacingEnd31 S f V U₀ =
      f (n:=n₀) (originalResidueGraphOldRightPrefix31 S Q b U) (by
        rw [originalResidueGraphOldRightPrefix31,deg_append,deg_cons,deg_map]
        simpa only [U₀,deg_cons] using hQ) :=
  originalResidueGraphLastAnchorSignedFollowing_mixed31 S f
    (originalResidueGraphLeftAnchorEndPrefix31 S V (Table.Walk.nil (L:=(G)) (Sum.inl ()))) b U
    (originalResidueGraphSeamFaceEndPrefix_grade31 S V (Table.Walk.nil (L:=(G)) (Sum.inl ()))
      (Table.Walk.cons (p:=q) b U)
      (originalResidueGraphSeamFaceFirstGrade31 S (r:=r) V (Table.Walk.cons (p:=q) b U)))

private theorem originalResidueGraphLastAnchorSignedFollowing_pure_at31
    (f : TermsAt (G) r) (Q : Table.Walk (G) (.inl ()) (.inl ())) (e : Q.deg+r=n) :
    originalResidueGraphLastAnchorSignedFollowing31 S f Q (Table.Walk.nil (L:=(D)) (K₀))
      (by rw [deg_nil,add_zero,e]) =
      (show ((G).hom (.inr (K₀)) (.inl ())).X n from
        f (x:=.inl ()) (y:=.inl ()) (n:=n) Q e) := by
  subst n
  exact originalResidueGraphLastAnchorSignedFollowing_pure31 S f Q

theorem originalResidueGraphSeamFacingEnd_pure31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () ()) :
    let P := Table.Walk.nil (L:=(G)) (Sum.inl ())
    let Q := originalResidueGraphLeftAnchorEndPrefix31 S V P
    let U₀ := Table.Walk.nil (L:=(D)) (K₀)
    let h := originalResidueGraphSeamFaceFirstGrade31 S (r:=r) V U₀
    let hQ := originalResidueGraphSeamFaceEndPrefix_grade31 S V P U₀ h
    let n₀ := (originalResidueGraphAnchorRightRemainder31 S V U₀).deg+r
    originalResidueGraphSeamFacingEnd31 S f V U₀ =
      (show ((G).hom (.inr (K₀)) (.inl ())).X n₀ from
        f (x:=.inl ()) (y:=.inl ()) (n:=n₀) Q (by simpa only [U₀,deg_nil,add_zero] using hQ)) := by
  intro P Q U₀ h hQ n₀
  have e : Q.deg+r=n₀ := by simpa only [U₀,deg_nil,add_zero] using hQ
  exact originalResidueGraphLastAnchorSignedFollowing_pure_at31 S f Q e

#print axioms originalResidueGraphSeamFacingEnd_mixed31
#print axioms originalResidueGraphSeamFacingEnd_pure31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
