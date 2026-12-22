import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroBoundary31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldMatrixContraction31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31

/-! Go back from an actual boundary in the selected literal Fold model
to an actual contraction of the same native total d+h. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private abbrev foldContractReverseTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => foldContractReverseTable31 F

theorem actualCohsFoldLiteral_totalContractionOfIdentZero31
    (A : actualKoszulFiniteProjectiveObj31 F)
    (h : (ℒ).ident (actualCohsFoldLabel31 A) = 0) :
    ∃ G : Module.End (P k I) (foldTotalCarrier31 A.val),
      foldTotalCurved31 A.val * G + G * foldTotalCurved31 A.val = 1 := by
  classical
  let Q := actualCohsFoldLabel31 A
  let R := (ℒ).hom Q Q
  let φ : k →+* P k I := algebraMap k (P k I)
  obtain ⟨H,hH⟩ := Table.originalHZero_literal_identZero_boundary31 (ℒ) Q h
  let H' := Z2.raw φ (q:=Q) (r:=Q) H
  have hR : Z2.raw φ (q:=Q) (r:=Q) (R.d (-1) H) = 1 :=
    (congrArg (Z2.raw φ (q:=Q) (r:=Q) (n:=0)) hH).trans (Z2.entry_id φ Q)
  have hm := (Z2.entry_d (q:=Q) (r':=Q) φ H).symm.trans hR
  let D : Matrix Q.down.size.idx Q.down.size.idx (P k I) := Q.down.D
  change D*H' - DiagonalWeights.twist (-1) (H'*D) = 1 at hm
  have hM : D*H'+H'*D = 1 := by
    simpa only [DiagonalWeights.twist,show (-1:ℤ)%2≠0 by decide,if_false,sub_neg_eq_add] using hm
  let V := (foldFramedFactor31 A.val A.property).size.idx
  let Hf : Matrix V V (P k I) := H'
  let Df : Matrix V V (P k I) := (foldFramedFactor31 A.val A.property).D
  have hF : Df*Hf+Hf*Df = 1 := hM
  exact ⟨_,foldFramedCoords_totalContraction31 A.val A.property Hf hF⟩

#print axioms actualCohsFoldLiteral_totalContractionOfIdentZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
