import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixUnaryLetter31
import HigherReconstruction.DiagonalWalkRawLinearFaces31

/-! Restrict one actual cochain to the original differentiated
right slot after the seam insertion. The cochain gives a genuine
linear coefficient map of that original native Hom. Nothing is
extended to a global contracting homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraphOffAnchor_unaryCoeffRead31 {B X Y : S.supported.Obj}
    (f : multilinearTerms31 (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    let a := nativeHochWalkSlotAt31 U i
    let A := originalResidueGraphOffAnchorSuffixSlot31 S (originalResidueGraphOldRightPrefix31 S V b P) U i
    let B := originalResidueGraphOffAnchorSuffixSlot31 S (originalResidueGraphInsertedRightPrefix31 S V b P) U i
    ∀ h : B.headWord.deg+((a.degree+1)-1+A.tailWord.deg)+r=n,
      ∃ E : (S.supported.dg.hom a.sourceLabel a.targetLabel).X (a.degree+1) →ₗ[k]
          ((G).hom (.inr Y) (.inl ())).X n,
        (∀ x, E x = twist (V.deg+r-1)
          (Slot (rawCoeff31 f.val) B.headWord A.tailWord (p:=a.degree+1) (n:=n) h
            ((Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1) x))) ∧
        E ((S.supported.dg.hom a.sourceLabel a.targetLabel).d a.degree a.letter) =
          twist (V.deg+r-1) (Slot (rawCoeff31 f.val) B.headWord A.tailWord (p:=a.degree+1) (n:=n) h
            (((G).hom A.sourceLabel A.targetLabel).d A.degree A.letter)) := by
  intro a A B h
  have hf : Multilinear (rawCoeff31 f.val) := f.property
  obtain ⟨M,hM⟩ := hf (p:=a.degree+1) (n:=n) B.headWord A.tailWord h
  let Q := (Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1)
  let T := rawTwistLM31 (k:=k) (((G).hom (.inr Y) (.inl ())).X n) (V.deg+r-1)
  let E := T.comp (M.comp Q)
  have hE (x : (S.supported.dg.hom a.sourceLabel a.targetLabel).X (a.degree+1)) :
      E x = twist (V.deg+r-1)
        (Slot (rawCoeff31 f.val) B.headWord A.tailWord (p:=a.degree+1) (n:=n) h (Q x)) :=
    (rawTwistLM31_apply (k:=k) _ (V.deg+r-1) (M (Q x))).trans
      (congrArg (twist (V.deg+r-1)) (hM (Q x)).symm)
  refine ⟨E,hE,?_⟩
  let x := (S.supported.dg.hom a.sourceLabel a.targetLabel).d a.degree a.letter
  have hd : ((G).hom A.sourceLabel A.targetLabel).d A.degree A.letter = Q x :=
    originalResidueGraphOffAnchor_rightLetter_d31 S (originalResidueGraphOldRightPrefix31 S V b P) U i
  exact (hE x).trans (congrArg (twist (V.deg+r-1))
    (slot_congr (rawCoeff31 f.val) B.headWord A.tailWord hd.symm))

#print axioms originalResidueGraphOffAnchor_unaryCoeffRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
