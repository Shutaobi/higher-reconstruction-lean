import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixUnaryLetter31
import HigherReconstruction.DiagonalWalkActualCycles31

/-! The scalar of the genuine original selected interior unary
face. The derivative is taken on the same native right letter
before its literal push into the graph. The coefficient is
evaluated on the same supplied graph cocycle. -/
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

theorem originalResidueGraphRightSeam_cycleInsideDegree31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (r : ℤ) :
    let a := nativeHochWalkSlotAt31 U i
    let A := originalResidueGraphInsertedRightPrefix31 S V b P
    let B := originalResidueGraphOffAnchorSuffixSlot31 S A U i
    B.headWord.deg+(B.degree-1+B.tailWord.deg)+r+1 =
      B.headWord.deg+((a.degree+1)-1+B.tailWord.deg)+r := by
  intro a A B
  have hd : B.degree=a.degree := rfl
  omega

theorem originalResidueGraphRightSeam_cycleInsideScalar31 {B X Y : S.supported.Obj}
    (ζ : Table.Walk.Cycle (G) r)
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    let a := nativeHochWalkSlotAt31 U i
    let A := originalResidueGraphInsertedRightPrefix31 S V b P
    let B := originalResidueGraphOffAnchorSuffixSlot31 S A U i
    ∀ h : B.headWord.deg+(B.degree-1+B.tailWord.deg)+r+1=n,
      inside (p:=B.degree) (n:=n) ζ.terms B.headWord B.letter B.tailWord h =
        -twist (B.headWord.deg+r)
          (Slot ζ.terms B.headWord B.tailWord (p:=a.degree+1) (n:=n)
            ((originalResidueGraphRightSeam_cycleInsideDegree31 S V b P U i r).symm.trans h)
            ((Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1)
              ((S.supported.dg.hom a.sourceLabel a.targetLabel).d a.degree a.letter))) := by
  intro a A B h
  have hd : ((G).hom B.sourceLabel B.targetLabel).d B.degree B.letter =
      (Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1)
        ((S.supported.dg.hom a.sourceLabel a.targetLabel).d a.degree a.letter) :=
    originalResidueGraphOffAnchor_rightLetter_d31 S A U i
  exact congrArg (fun x : ((G).hom (.inr Y) (.inl ())).X n => -twist (B.headWord.deg+r) x)
    (slot_congr ζ.terms B.headWord B.tailWord hd)

#print axioms originalResidueGraphRightSeam_cycleInsideDegree31
#print axioms originalResidueGraphRightSeam_cycleInsideScalar31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
