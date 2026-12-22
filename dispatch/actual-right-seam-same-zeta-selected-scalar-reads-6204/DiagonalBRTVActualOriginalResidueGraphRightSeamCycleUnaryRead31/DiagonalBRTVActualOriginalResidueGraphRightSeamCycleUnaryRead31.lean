import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSeamReplacement31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixUnaryLetter31
import HigherReconstruction.DiagonalWalkActualCycles31

/-! Unary interpolation of the seam on the actual supplied graph
cocycle. This is a read of that representative, not an operation
on its Hochschild class independent of the representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraphRightSeam_cycleUnaryRead31 {B X Y : S.supported.Obj}
    (ζ : Table.Walk.Cycle (G) r)
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    let a := nativeHochWalkSlotAt31 U i
    let A := originalResidueGraphOffAnchorSuffixSlot31 S (originalResidueGraphOldRightPrefix31 S V b P) U i
    let B := originalResidueGraphOffAnchorSuffixSlot31 S (originalResidueGraphInsertedRightPrefix31 S V b P) U i
    let c := (S.supported.dg.hom a.sourceLabel a.targetLabel).d a.degree a.letter
    ∀ h : B.headWord.deg+((a.degree+1)-1+A.tailWord.deg)+r=n,
      originalResidueGraphRightSeamEval31 S ζ.terms V b P (a.headWord.append (.cons c a.tailWord))
          (originalResidueGraphRightSeam_rejoinDegree31 S
            (originalResidueGraphInsertedRightPrefix31 S V b P) a.headWord a.tailWord c h) =
        twist (V.deg+r-1) (Slot ζ.terms B.headWord A.tailWord (p:=a.degree+1) (n:=n) h
          (((G).hom A.sourceLabel A.targetLabel).d A.degree A.letter)) := by
  intro a A B c h
  have hr := originalResidueGraphRightSeam_replacement_read31 S ζ.terms V b P a.headWord a.tailWord c h
  have hd := originalResidueGraphOffAnchor_rightLetter_d31 S
    (originalResidueGraphOldRightPrefix31 S V b P) U i
  exact hr.trans (congrArg (twist (V.deg+r-1)) (slot_congr ζ.terms B.headWord A.tailWord hd.symm))

#print axioms originalResidueGraphRightSeam_cycleUnaryRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
