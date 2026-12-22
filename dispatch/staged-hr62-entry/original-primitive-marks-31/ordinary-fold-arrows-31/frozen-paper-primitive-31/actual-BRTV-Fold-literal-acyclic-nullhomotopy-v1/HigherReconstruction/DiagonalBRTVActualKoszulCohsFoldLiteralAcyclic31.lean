import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedContractionRaw31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldCurvedContraction31

/-! The image of a genuinely acyclic bounded termwise projective
native strict K object has an actual degree −1 contraction in the
original literal matrix dg model, not merely zero Cokernel data. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualCohsFoldLiteral_acyclicContract31
    (A : actualKoszulFiniteProjectiveObj31 F) (h : Acyclic A.val.base.cochain) :
    ∃ H : ((Z2.literal (algebraMap k (P k I)) F).dg.hom
        (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).X (-1),
      ((Z2.literal (algebraMap k (P k I)) F).dg.hom (actualCohsFoldLabel31 A)
        (actualCohsFoldLabel31 A)).d (-1) H =
          (Z2.literal (algebraMap k (P k I)) F).dg.id (actualCohsFoldLabel31 A) := by
  classical
  obtain ⟨G,hG⟩ := foldActualCurvedContraction31 A.val h A.property
  let H : ((Z2.literal (algebraMap k (P k I)) F).dg.hom
        (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).X (-1) :=
    ⟨foldFramedProjectedHRaw31 A.val A.property G,foldFramedProjectedHRaw_grade31 A.val A.property G⟩
  refine ⟨H,?_⟩
  apply Subtype.ext
  change Z2.raw (algebraMap k (P k I)) (((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1) H) =
    Z2.raw (algebraMap k (P k I)) ((Z2.literal (algebraMap k (P k I)) F).dg.id (actualCohsFoldLabel31 A))
  refine (Z2.entry_d (q:=actualCohsFoldLabel31 A) (r':=actualCohsFoldLabel31 A)
      (algebraMap k (P k I)) H).trans ?_
  refine Eq.trans ?_ (Z2.entry_id (algebraMap k (P k I)) (actualCohsFoldLabel31 A)).symm
  change (foldFramedFactor31 A.val A.property).D * foldFramedProjectedHRaw31 A.val A.property G -
    DiagonalWeights.twist (-1) (foldFramedProjectedHRaw31 A.val A.property G *
      (foldFramedFactor31 A.val A.property).D) = _
  simpa only [DiagonalWeights.twist,show (-1:ℤ)%2≠0 by decide,if_false,sub_neg_eq_add] using
    foldFramedProjectedHRaw_contract31 A.val A.property G hG

#print axioms actualCohsFoldLiteral_acyclicContract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
