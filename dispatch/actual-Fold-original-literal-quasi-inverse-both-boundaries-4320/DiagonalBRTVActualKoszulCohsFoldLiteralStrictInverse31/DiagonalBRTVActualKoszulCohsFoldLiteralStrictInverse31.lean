import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedProjectedCurved31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldQuasiGradedInverse31

/-! The cone-derived inverse is an actual closed zero-degree literal
matrix. The odd pieces are actual degree-minus-one entries of that table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualCohsFoldLiteralInverseCycle31 {A B : actualKoszulFiniteProjectiveObj31 F}
    {f : A.val ⟶ B.val} (Q : ActualFoldNativeQuasiInverse31 f) :
    (Z2.literal (algebraMap k (P k I)) F).dg.ZMap (actualCohsFoldLabel31 B) (actualCohsFoldLabel31 A) 0 := by
  let V : ((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (actualCohsFoldLabel31 B) (actualCohsFoldLabel31 A)).X 0 :=
    ⟨foldFramedEvenRaw31 B.property A.property Q.v,foldFramedEvenRaw_grade31 B.property A.property Q.v⟩
  refine ⟨V,?_⟩
  apply Subtype.ext
  change Z2.raw (algebraMap k (P k I)) (((Z2.literal (algebraMap k (P k I)) F).dg.hom
    (actualCohsFoldLabel31 B) (actualCohsFoldLabel31 A)).d 0 V) = 0
  refine (Z2.entry_d (f:=F) (q:=actualCohsFoldLabel31 B) (r':=actualCohsFoldLabel31 A)
    (algebraMap k (P k I)) V).trans ?_
  change (foldFramedFactor31 A.val A.property).D * foldFramedEvenRaw31 B.property A.property Q.v -
    DiagonalWeights.twist 0 (foldFramedEvenRaw31 B.property A.property Q.v *
      (foldFramedFactor31 B.val B.property).D) = 0
  rw [show ∀ x, DiagonalWeights.twist 0 x = x from fun _ => rfl,
    foldFramedEvenDCommute31 B.property A.property Q.v Q.closed Q.v₀ Q.v₁,sub_self]

def actualCohsFoldLiteralOdd31 (A : actualKoszulFiniteProjectiveObj31 F)
    (H : Module.End (P k I) (foldTotalCarrier31 A.val)) :
    ((Z2.literal (algebraMap k (P k I)) F).dg.hom (actualCohsFoldLabel31 A)
        (actualCohsFoldLabel31 A)).X (-1) :=
  ⟨foldFramedOddRaw31 A.property A.property H,foldFramedOddRaw_grade31 A.property A.property H⟩

theorem actualCohsFoldLiteralOdd_diff31 (A : actualKoszulFiniteProjectiveObj31 F)
    (H S : Module.End (P k I) (foldTotalCarrier31 A.val))
    (hH : foldTotalCurved31 A.val * H + H * foldTotalCurved31 A.val = S)
    (h₀ : (foldParityProject31 A.val 1).comp H = H.comp (foldParityProject31 A.val 0))
    (h₁ : (foldParityProject31 A.val 0).comp H = H.comp (foldParityProject31 A.val 1)) :
    Z2.raw (algebraMap k (P k I)) (((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1) (actualCohsFoldLiteralOdd31 A H)) =
      foldFramedEvenRaw31 A.property A.property S := by
  refine (Z2.entry_d (f:=F) (q:=actualCohsFoldLabel31 A) (r':=actualCohsFoldLabel31 A)
    (algebraMap k (P k I)) (actualCohsFoldLiteralOdd31 A H)).trans ?_
  change (foldFramedFactor31 A.val A.property).D * foldFramedOddRaw31 A.property A.property H -
    DiagonalWeights.twist (-1) (foldFramedOddRaw31 A.property A.property H *
      (foldFramedFactor31 A.val A.property).D) = _
  simpa only [DiagonalWeights.twist,show (-1:ℤ)%2≠0 by decide,if_false,sub_neg_eq_add] using
    foldFramedOddContract31 A.property H S hH h₀ h₁

#print axioms actualCohsFoldLiteralInverseCycle31
#print axioms actualCohsFoldLiteralOdd_diff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
