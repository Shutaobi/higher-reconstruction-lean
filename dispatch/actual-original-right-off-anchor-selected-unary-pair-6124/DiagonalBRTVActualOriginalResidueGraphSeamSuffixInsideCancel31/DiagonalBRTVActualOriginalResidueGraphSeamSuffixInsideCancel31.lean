import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixSlotDegree31
import HigherReconstruction.DiagonalWalkInsideFaceSignedPrefix31

/-! Exactly two original off-anchor unary face terms cancel for
the selected literal right slot. The selected arrow and tail
are shared, and the only cochain hypothesis is the read of the
single differentiated-slot coefficient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraphOffAnchor_inside_cancel31 {B X Y : S.supported.Obj}
    (f : TermsAt (G) r) (g : TermsAt (G) (r-1))
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    let A := originalResidueGraphOffAnchorOldSlot31 S V b P U i
    let B := originalResidueGraphOffAnchorInsertedSlot31 S V b P U i
    ∀ (h : A.headWord.deg+(A.degree-1+A.tailWord.deg)+(r-1)+1=n)
      (hread : Slot g A.headWord A.tailWord (p:=A.degree+1) (n:=n) (by omega)
          (((G).hom A.sourceLabel A.targetLabel).d A.degree A.letter) =
        twist (V.deg+r-1)
          (Slot f B.headWord A.tailWord (p:=A.degree+1) (n:=n) (by
              have e : A.headWord.deg+(r-1)=B.headWord.deg+r :=
                originalResidueGraphOffAnchor_slot_degree31 S V b P U i r
              omega)
            (((G).hom A.sourceLabel A.targetLabel).d A.degree A.letter))),
      inside (p:=A.degree) (n:=n) g A.headWord A.letter A.tailWord h +
        twist (V.deg+r) (inside (p:=A.degree) (n:=n) f B.headWord A.letter A.tailWord
          (by
            have e : A.headWord.deg+(r-1)=B.headWord.deg+r :=
              originalResidueGraphOffAnchor_slot_degree31 S V b P U i r
            omega)) = 0 := by
  intro A B h hread
  have e : A.headWord.deg+(r-1)=B.headWord.deg+r :=
    originalResidueGraphOffAnchor_slot_degree31 S V b P U i r
  have hv := inside_signedPrefix_cancel31 f g A.headWord B.headWord
    A.letter A.tailWord (V.deg+r-1) e h hread
  have ht : V.deg+r-1+1=V.deg+r := by omega
  rw [ht] at hv
  exact hv

#print axioms originalResidueGraphOffAnchor_inside_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
