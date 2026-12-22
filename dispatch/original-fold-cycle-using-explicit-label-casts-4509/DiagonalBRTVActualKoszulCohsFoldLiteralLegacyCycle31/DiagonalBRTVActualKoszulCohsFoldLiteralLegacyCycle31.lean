import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLegacyRead31

/-! The previously fixed ordinary Fold strict cycle equals the actual current all-degree restriction on the same literal label; equality is checked on the exact underlying matrix. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

private theorem literalClosed_of_raw_eq31 {Q T : Z2.Label F}
    {x y : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0}
    (h : Z2.raw (algebraMap k (P k I)) x.val = Z2.raw (algebraMap k (P k I)) y.val) :
    x = y := by
  apply Subtype.ext
  apply Subtype.ext
  exact h

private def literalClosedCast31 {Q T Q' T' : Z2.Label F}
    (hq : Q = Q') (ht : T = T')
    (z : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q' T' 0) :
    (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0 := by
  cases hq
  cases ht
  exact z

private theorem literalClosedCast_rawHEq31 {Q T Q' T' : Z2.Label F}
    (hq : Q = Q') (ht : T = T')
    (z : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q' T' 0) :
    HEq (Z2.raw (algebraMap k (P k I)) (literalClosedCast31 hq ht z).val)
      (Z2.raw (algebraMap k (P k I)) z.val) := by
  cases hq
  cases ht
  rfl

variable [Fintype I]

def actualCohsFoldLiteralLegacyCycle31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : A.val ⟶ B.val) :
    (Z2.literal (algebraMap k (P k I)) F).dg.ZMap (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B) 0 :=
  literalClosedCast31 (actualCohsFoldLiteral_legacyLabel31 A) (actualCohsFoldLiteral_legacyLabel31 B)
    (foldLiteralClosed31 A.property B.property f)

theorem actualCohsFoldLiteral_legacyCycle31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : A.val ⟶ B.val) :
    actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) f =
      actualCohsFoldLiteralLegacyCycle31 (A:=A) (B:=B) f := by
  have hb : HEq (Z2.raw (algebraMap k (P k I)) (actualCohsFoldLiteralLegacyCycle31 (A:=A) (B:=B) f).val)
      (Z2.raw (algebraMap k (P k I)) (foldLiteralClosed31 A.property B.property f).val) :=
    literalClosedCast_rawHEq31 (actualCohsFoldLiteral_legacyLabel31 A)
      (actualCohsFoldLiteral_legacyLabel31 B) (foldLiteralClosed31 A.property B.property f)
  apply literalClosed_of_raw_eq31 (Q:=actualCohsFoldLabel31 A) (T:=actualCohsFoldLabel31 B)
  exact eq_of_heq ((actualCohsFoldLiteral_legacyRaw31 (A:=A) (B:=B) f).trans hb.symm)

#print axioms actualCohsFoldLiteralLegacyCycle31
#print axioms actualCohsFoldLiteral_legacyCycle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
