import HigherReconstruction.DiagonalBRTVActualKoszulKFreeFoldContraction31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedContractionRaw31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31
import HigherReconstruction.DiagonalBRTVAffineAbsoluteGenerator31

/-! The original framed MF of K(P,F)⊗C has the actual odd boundary
representing its identity. In particular its zero H⁰ identity is about
the same literal Fold as the genuine projective Cohs functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4300

private abbrev literalKFreeFoldOriginalTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalKFreeFoldOriginalTable31 F

variable [Fintype I] in
theorem actualCohsFoldLiteral_contract_of_total31
    (A : actualKoszulFiniteProjectiveObj31 F)
    (G : Module.End (P k I) (foldTotalCarrier31 A.val))
    (hG : foldTotalCurved31 A.val * G + G * foldTotalCurved31 A.val = 1) :
    ∃ H : ((ℒ).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).X (-1),
      ((ℒ).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1) H =
        (ℒ).id (actualCohsFoldLabel31 A) := by
  classical
  let H : ((ℒ).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).X (-1) :=
    ⟨foldFramedProjectedHRaw31 A.val A.property G,foldFramedProjectedHRaw_grade31 A.val A.property G⟩
  refine ⟨H,?_⟩
  apply Subtype.ext
  change Z2.raw (algebraMap k (P k I)) (((ℒ).hom
      (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1) H) =
    Z2.raw (algebraMap k (P k I)) ((ℒ).id (actualCohsFoldLabel31 A))
  refine (Z2.entry_d (q:=actualCohsFoldLabel31 A) (r':=actualCohsFoldLabel31 A)
      (algebraMap k (P k I)) H).trans ?_
  refine Eq.trans ?_ (Z2.entry_id (algebraMap k (P k I)) (actualCohsFoldLabel31 A)).symm
  change (foldFramedFactor31 A.val A.property).D * foldFramedProjectedHRaw31 A.val A.property G -
    DiagonalWeights.twist (-1) (foldFramedProjectedHRaw31 A.val A.property G *
      (foldFramedFactor31 A.val A.property).D) = _
  simpa only [DiagonalWeights.twist,show (-1:ℤ)%2≠0 by decide,if_false,sub_neg_eq_add] using
    foldFramedProjectedHRaw_contract31 A.val A.property G hG

def literalKFreeFoldProjective31 (F : P k I) (C : BoundedCoh (P k I))
    (hC : NativeBoundedProjective31 C) : actualKoszulFiniteProjectiveObj31 F :=
  ⟨literalKFreeCone31 F C, fun i => by
    letI : Module.Projective (P k I) (C.cochain.X i) := hC i
    letI : Module.Projective (P k I) (C.cochain.X (i+1)) := hC (i+1)
    change Module.Projective (P k I) (C.cochain.X i × C.cochain.X (i+1))
    infer_instance⟩

variable [Fintype I] in
theorem literalKFreeFoldOriginal_identZero31 (C : BoundedCoh (P k I))
    (hC : NativeBoundedProjective31 C) :
    (ℒ).ident (actualCohsFoldLabel31 (literalKFreeFoldProjective31 F C hC)) = 0 := by
  let A := literalKFreeFoldProjective31 F C hC
  obtain ⟨H,hH⟩ := actualCohsFoldLiteral_contract_of_total31 A
    (literalKFreeFoldCross31 F C) (literalKFreeFoldCross_contract31 F C)
  exact Z2.EPAbsolute31.epLiteralIdentityBoundary_HZero31 (ℒ) H hH

#print axioms actualCohsFoldLiteral_contract_of_total31
#print axioms literalKFreeFoldProjective31
#print axioms literalKFreeFoldOriginal_identZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
