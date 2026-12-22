import HigherReconstruction.DiagonalBRTVActualKoszulFoldContractibleConeWitness31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralQuasiInvertible31

/-! An actual contracted native Fold cone inverts the very same
strict Fold arrow in the literal table, including both original -1
boundaries. This does not assert existence of the contraction for
all second-perfect denominators. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
open DiagonalClasses (cls_eq)
open DiagonalEnriched (boundary_at)
universe u v w
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private theorem foldClass_identity_sub_of_native_boundary31 {S : Type w}
    (L : Table.{u,v,w} k S) (U : S) (z : L.ZMap U U 0)
    (w : (L.hom U U).X (-1)) (hw : (L.hom U U).d (-1) w = L.id U-z.val) :
    Table.degreeZero z = L.ident U := by
  let e : L.ZMap U U 0 := ⟨L.id U,L.closed U⟩
  have hb := (boundary_at (D:=L.hom U U) (n:=(-1:ℤ)) (e.val-z.val)).mpr ⟨w,hw⟩
  exact ((cls_eq e z).mpr hb).symm

theorem actualCohsFoldLiteral_contractibleConeInvertible31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : A.val ⟶ B.val)
    (G : Module.End (P k I) (foldTotalCarrier31 (nativeKoszulCone31 f)))
    (hG : foldTotalCurved31 (nativeKoszulCone31 f) * G + G * foldTotalCurved31 (nativeKoszulCone31 f) = 1) :
    (Z2.literal (algebraMap k (P k I)) F).dg.Invertible
      (Table.degreeZero (actualCohsFoldLiteralStrictCycle31 f)) := by
  obtain ⟨Q⟩ := foldActualNativeContractibleCone_gradedWitness31 f G hG
  let L := (Z2.literal (algebraMap k (P k I)) F).dg
  let g := actualCohsFoldLiteralInverseCycle31 Q
  let h := actualCohsFoldLiteralStrictCycle31 f
  let e := zero_add (0 : ℤ)
  refine ⟨Table.degreeZero g, ?_,?_⟩
  · exact (L.comp_cls e g h).trans (foldClass_identity_sub_of_native_boundary31 L
      (actualCohsFoldLabel31 A) (L.zcomp e g h) (actualCohsFoldLiteralOdd31 A Q.a)
        (actualCohsFoldLiteral_inverseRight31 Q))
  · exact (L.comp_cls e h g).trans (foldClass_identity_sub_of_native_boundary31 L
      (actualCohsFoldLabel31 B) (L.zcomp e h g) (actualCohsFoldLiteralOdd31 B Q.b)
        (actualCohsFoldLiteral_inverseLeft31 Q))

#print axioms actualCohsFoldLiteral_contractibleConeInvertible31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
