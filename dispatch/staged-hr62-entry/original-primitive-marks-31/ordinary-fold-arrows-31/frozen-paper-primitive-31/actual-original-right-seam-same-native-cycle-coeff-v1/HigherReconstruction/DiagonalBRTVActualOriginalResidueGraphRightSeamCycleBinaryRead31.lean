import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSeamReplacement31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixBinaryProduct31
import HigherReconstruction.DiagonalWalkActualCycles31

/-! Binary interpolation of the seam on the supplied native graph
cocycle. Retain the original following arrow and shorten precisely
that actual right suffix by its displayed native product. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraphRightSeam_cycleBinaryRead31 {B X Y : S.supported.Obj}
    (ζ : Table.Walk.Cycle (G) r)
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1<nativeHochWalkLength31 U) :
    let a := nativeHochWalkSlotAt31 U i
    let c := NativeHochWalkSlot31.followingHead31 a hi
    let A := originalResidueGraphOffAnchorOldSlot31 S V b P U i
    let B := originalResidueGraphOffAnchorInsertedSlot31 S V b P U i
    let C := originalResidueGraphOffAnchorSuffixFollowing31 S
      (originalResidueGraphOldRightPrefix31 S V b P) U i hi
    let d := S.supported.dg.m (a:=c.middle) (b:=a.sourceLabel) (c:=a.targetLabel) rfl a.letter c.letter
    ∀ h : B.headWord.deg+((a.degree+c.degree)-1+C.tailWord.deg)+r=n,
      originalResidueGraphRightSeamEval31 S ζ.terms V b P (a.headWord.append (.cons d c.tailWord))
          (originalResidueGraphRightSeam_rejoinDegree31 S
            (originalResidueGraphInsertedRightPrefix31 S V b P) a.headWord c.tailWord d h) =
        twist (V.deg+r-1) (Slot ζ.terms B.headWord C.tailWord (p:=a.degree+c.degree) (n:=n) h
          ((G).m (a:=C.middle) (b:=A.sourceLabel) (c:=A.targetLabel) rfl A.letter C.letter)) := by
  intro a c A B C d h
  have hr := originalResidueGraphRightSeam_replacement_read31 S ζ.terms V b P a.headWord c.tailWord d h
  have hm := originalResidueGraphOffAnchor_rightLetters_product31 S
    (originalResidueGraphOldRightPrefix31 S V b P) U i hi
  exact hr.trans (congrArg (twist (V.deg+r-1)) (slot_congr ζ.terms B.headWord C.tailWord hm.symm))

#print axioms originalResidueGraphRightSeam_cycleBinaryRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
