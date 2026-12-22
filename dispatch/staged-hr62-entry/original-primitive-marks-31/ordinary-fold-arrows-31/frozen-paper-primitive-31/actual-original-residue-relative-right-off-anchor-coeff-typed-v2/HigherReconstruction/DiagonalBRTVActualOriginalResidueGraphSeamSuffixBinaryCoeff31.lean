import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixBinaryProduct31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixSlotDegree31
import HigherReconstruction.DiagonalWalkRawLinearFaces31

/-! Restrict an actual cochain to the collapsed product at the
chosen original right slot. The coefficient is linear in the
native product variable and is read on the same right tail.
This makes no assertion about the sum of the binary faces. -/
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

theorem originalResidueGraphOffAnchor_binaryCoeffRead31 {B X Y : S.supported.Obj}
    (f : multilinearTerms31 (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1<nativeHochWalkLength31 U) :
    let a := nativeHochWalkSlotAt31 U i
    let c := NativeHochWalkSlot31.followingHead31 a hi
    let A := originalResidueGraphOffAnchorOldSlot31 S V b P U i
    let B := originalResidueGraphOffAnchorInsertedSlot31 S V b P U i
    let C := originalResidueGraphOffAnchorSuffixFollowing31 S
      (originalResidueGraphOldRightPrefix31 S V b P) U i hi
    ∀ h : B.headWord.deg+((a.degree+c.degree)-1+C.tailWord.deg)+r=n,
      ∃ E : (S.supported.dg.hom c.middle a.targetLabel).X (a.degree+c.degree) →ₗ[k]
          ((G).hom (.inr Y) (.inl ())).X n,
        (∀ x, E x = twist (V.deg+r-1)
          (Slot (rawCoeff31 f.val) B.headWord C.tailWord (p:=a.degree+c.degree) (n:=n) h
            ((Table.Graph.right (F)).push c.middle a.targetLabel (a.degree+c.degree) x))) ∧
        E (S.supported.dg.m (a:=c.middle) (b:=a.sourceLabel) (c:=a.targetLabel)
            rfl a.letter c.letter) =
          twist (V.deg+r-1)
            (Slot (rawCoeff31 f.val) B.headWord C.tailWord (p:=a.degree+c.degree) (n:=n) h
              ((G).m (a:=C.middle) (b:=A.sourceLabel) (c:=A.targetLabel) rfl A.letter C.letter)) := by
  intro a c A B C h
  have hf : Multilinear (rawCoeff31 f.val) := f.property
  obtain ⟨M,hM⟩ := hf (p:=a.degree+c.degree) (n:=n) B.headWord C.tailWord h
  let Q := (Table.Graph.right (F)).push c.middle a.targetLabel (a.degree+c.degree)
  let T := rawTwistLM31 (k:=k) (((G).hom (.inr Y) (.inl ())).X n) (V.deg+r-1)
  let E := T.comp (M.comp Q)
  have hE (x : (S.supported.dg.hom c.middle a.targetLabel).X (a.degree+c.degree)) :
      E x = twist (V.deg+r-1)
        (Slot (rawCoeff31 f.val) B.headWord C.tailWord (p:=a.degree+c.degree) (n:=n) h (Q x)) :=
    (rawTwistLM31_apply (k:=k) _ (V.deg+r-1) (M (Q x))).trans
      (congrArg (twist (V.deg+r-1)) (hM (Q x)).symm)
  refine ⟨E,hE,?_⟩
  let x := S.supported.dg.m (a:=c.middle) (b:=a.sourceLabel) (c:=a.targetLabel) rfl a.letter c.letter
  have hm : (G).m (a:=C.middle) (b:=A.sourceLabel) (c:=A.targetLabel) rfl A.letter C.letter = Q x :=
    originalResidueGraphOffAnchor_rightLetters_product31 S
      (originalResidueGraphOldRightPrefix31 S V b P) U i hi
  exact (hE x).trans (congrArg (twist (V.deg+r-1))
    (slot_congr (rawCoeff31 f.val) B.headWord C.tailWord hm.symm))

#print axioms originalResidueGraphOffAnchor_binaryCoeffRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
