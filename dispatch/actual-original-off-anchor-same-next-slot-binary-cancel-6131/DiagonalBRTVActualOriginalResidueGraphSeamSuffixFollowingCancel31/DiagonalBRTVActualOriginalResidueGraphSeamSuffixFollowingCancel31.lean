import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixFollowingSlot31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixSlotDegree31
import HigherReconstruction.DiagonalWalkFollowingFaceSignedPrefix31

/-! The two original binary faces at one nonterminal off-anchor
slot. Actual right successor and tail data are obtained from the
same native path. Only the coefficient on the native binary
product is stipulated. No sum over positions is taken. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraphOffAnchor_following_cancel31 {B X Y : S.supported.Obj}
    (f : TermsAt (G) r) (g : TermsAt (G) (r-1))
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1<nativeHochWalkLength31 U) :
    let A := originalResidueGraphOffAnchorOldSlot31 S V b P U i
    let B := originalResidueGraphOffAnchorInsertedSlot31 S V b P U i
    let C := originalResidueGraphOffAnchorSuffixFollowing31 S
      (originalResidueGraphOldRightPrefix31 S V b P) U i hi
    ∀ (h : A.headWord.deg+(A.degree-1+A.tailWord.deg)+(r-1)+1=n)
      (hread : Slot g A.headWord C.tailWord (p:=A.degree+C.degree) (n:=n) (by
          have hC : A.tailWord.deg=C.degree-1+C.tailWord.deg :=
            following_cons_degree31 C.letter C.tailWord C.readsWord
          omega) ((G).m (a:=C.middle) (b:=A.sourceLabel) (c:=A.targetLabel)
            rfl A.letter C.letter) =
        twist (V.deg+r-1)
          (Slot f B.headWord C.tailWord (p:=A.degree+C.degree) (n:=n) (by
              have e : A.headWord.deg+(r-1)=B.headWord.deg+r :=
                originalResidueGraphOffAnchor_slot_degree31 S V b P U i r
              have hC : A.tailWord.deg=C.degree-1+C.tailWord.deg :=
                following_cons_degree31 C.letter C.tailWord C.readsWord
              omega)
            ((G).m (a:=C.middle) (b:=A.sourceLabel) (c:=A.targetLabel) rfl A.letter C.letter))),
      following (p:=A.degree) (n:=n) g A.headWord A.letter A.tailWord h +
        twist (V.deg+r) (following (p:=A.degree) (n:=n) f B.headWord B.letter B.tailWord
          (by
            have e : A.headWord.deg+(r-1)=B.headWord.deg+r :=
              originalResidueGraphOffAnchor_slot_degree31 S V b P U i r
            have hTail : B.tailWord.deg=A.tailWord.deg := rfl
            omega)) = 0 := by
  intro A B C h hread
  have e : A.headWord.deg+(r-1)=B.headWord.deg+r :=
    originalResidueGraphOffAnchor_slot_degree31 S V b P U i r
  have hv := following_signedPrefix_cancel_of_cons31 f g A.headWord B.headWord
    A.letter A.tailWord C.letter C.tailWord (V.deg+r-1) e C.readsWord h hread
  have ht : V.deg+r-1+1=V.deg+r := by omega
  rw [ht] at hv
  exact hv

#print axioms originalResidueGraphOffAnchor_following_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
