import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixSlotDegree31
import HigherReconstruction.DiagonalWalkMappedFollowingRowsByTail31

/-! At the terminal right position of the same chosen native
word, the canonical actual slot has empty tail. Its two following
terms are the actual final faces, which cancel using precisely
the read of the g/f coefficients at those two prefixes. -/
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

theorem originalResidueGraphOffAnchor_terminalFollow_cancel31 {B X Y : S.supported.Obj}
    (f : TermsAt (G) r) (g : TermsAt (G) (r-1))
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1=nativeHochWalkLength31 U) :
    let A := originalResidueGraphOffAnchorOldSlot31 S V b P U i
    let B := originalResidueGraphOffAnchorInsertedSlot31 S V b P U i
    ∀ h : A.headWord.deg+(A.degree-1+A.tailWord.deg)+(r-1)+1=n,
      (g A.headWord (originalResidueGraphOffAnchor_slot_degree31 S V b P U i r) =
        twist (V.deg+r-1) (f B.headWord rfl)) →
      following (p:=A.degree) (n:=n) g A.headWord A.letter A.tailWord h +
        twist (V.deg+r) (following (p:=B.degree) (n:=n) f B.headWord B.letter B.tailWord (by
          have e : A.headWord.deg+(r-1)=B.headWord.deg+r :=
            originalResidueGraphOffAnchor_slot_degree31 S V b P U i r
          have hT : B.tailWord.deg=A.tailWord.deg := rfl
          have hP : B.degree=A.degree := rfl
          omega)) = 0 := by
  intro A B h hread
  let a := nativeHochWalkSlotAt31 U i
  have hLen : i.val+1+nativeHochWalkLength31 a.tailWord=nativeHochWalkLength31 U := a.tail_length31
  have ht₀ : nativeHochWalkLength31 a.tailWord=0 := by omega
  have ht : nativeHochWalkLength31 A.tailWord=0 :=
    (nativeHochWalkLength_map31 (Table.Graph.right (F)) a.tailWord).trans ht₀
  have e : A.headWord.deg+(r-1)=B.headWord.deg+r :=
    originalResidueGraphOffAnchor_slot_degree31 S V b P U i r
  have hv := following_signedPrefix_cancel_of_empty31 f g A.headWord B.headWord
    A.letter A.tailWord (V.deg+r-1) ht e hread h
  have hs : V.deg+r-1+1=V.deg+r := by omega
  rw [hs] at hv
  exact hv

#print axioms originalResidueGraphOffAnchor_terminalFollow_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
