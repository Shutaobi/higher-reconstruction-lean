import HigherReconstruction.DiagonalBRTVActualKoszulCohsTableCompose31
import HigherReconstruction.DiagonalMoritaTable
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! The native strict K dg source, and its genuine full part on
bounded finite P-projective complexes (the printed affine Cohs object
condition). Every operation is the original signed one, in all
degrees. This constructs no dg quotient comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh DiagonalWeights PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C D : KoszulBounded31 F}
set_option maxRecDepth 4700

private def actualCohsTableIdent31 (A : KoszulBounded31 F) : (actualCohsKLinearComplex31 A A).X 0 :=
  ⟨idHom A.base,actualKoszulCohsHom_id31 A⟩

theorem actualCohsTableComp_assoc31 {p q r n t : ℤ} (e : p+q=n) (h : n+r=t)
    (x : (actualCohsKLinearComplex31 C D).X p) (y : (actualCohsKLinearComplex31 B C).X q)
    (z : (actualCohsKLinearComplex31 A B).X r) :
    actualCohsTableComp31 h (actualCohsTableComp31 e x y) z =
      actualCohsTableComp31 (show p+(q+r)=t by omega) x (actualCohsTableComp31 rfl y z) := by
  apply Subtype.ext
  simp only [actualCohsTableComp_read31,actualRegrade_comp_outer31,actualRegrade_comp_inner31,
    compose_assoc,actualRegrade_trans31]

private theorem actualCohsTableTwist_read31 {q : ℤ} (p : ℤ) (x : (actualCohsKLinearComplex31 A B).X q) :
    (DiagonalWeights.twist p x).val = degreeSign (P k I) p • x.val := by
  by_cases hp : p%2=0
  · rw [DiagonalWeights.twist,degreeSign,if_pos hp,if_pos hp,one_smul]
  · rw [DiagonalWeights.twist,degreeSign,if_neg hp,if_neg hp,neg_one_smul]
    rfl

theorem actualCohsTableComp_leibniz31 {p q n : ℤ} (e : p+q=n)
    (x : (actualCohsKLinearComplex31 B C).X p) (y : (actualCohsKLinearComplex31 A B).X q) :
    (actualCohsKLinearComplex31 A C).d n (actualCohsTableComp31 e x y) =
      actualCohsTableComp31 (show p+1+q=n+1 by omega) ((actualCohsKLinearComplex31 B C).d p x) y +
        DiagonalWeights.twist p
          (actualCohsTableComp31 (show p+(q+1)=n+1 by omega) x ((actualCohsKLinearComplex31 A B).d q y)) := by
  apply Subtype.ext
  change delta n (actualCohsTableComp31 e x y).val =
    (actualCohsTableComp31 (show p+1+q=n+1 by omega) ((actualCohsKLinearComplex31 B C).d p x) y).val +
      (DiagonalWeights.twist p
        (actualCohsTableComp31 (show p+(q+1)=n+1 by omega) x ((actualCohsKLinearComplex31 A B).d q y))).val
  simp only [actualCohsTableTwist_read31,actualCohsTableComp_read31,actualCohsKLinear_d_read31,
    actualRegrade_delta31,delta_compose,actualRegrade_add31,actualRegrade_smul31,actualRegrade_trans31]

def actualKoszulCohsTable31 (F : P k I) : Table.{u,u,u+1} k (KoszulBounded31 F) where
  hom := actualCohsKLinearComplex31
  id := actualCohsTableIdent31
  m := actualCohsTableComp31
  closed A := Subtype.ext (idHom_closed A.base)
  unit x := by
    constructor
    · apply Subtype.ext
      rw [actualCohsTableComp_read31]
      change regrade _ (compose (idHom _) x.val) = x.val
      rw [BoundedCoh.comp_id_left,actualRegrade_trans31,actualRegrade_self31]
    · apply Subtype.ext
      rw [actualCohsTableComp_read31]
      change regrade _ (compose x.val (idHom _)) = x.val
      rw [BoundedCoh.comp_id_right,actualRegrade_trans31,actualRegrade_self31]
  assoc := by
    intro a b c d p q r n t e h x y z
    exact actualCohsTableComp_assoc31 e h x y z
  leibniz := by
    intro a b c p q n e x y
    exact actualCohsTableComp_leibniz31 e x y

abbrev actualKoszulFiniteProjectiveObj31 (F : P k I) :=
  {A : KoszulBounded31 F // NativeBoundedProjective31 A.base}

def actualKoszulFiniteProjectiveCohsTable31 (F : P k I) :
    Table.{u,u,u+1} k (actualKoszulFiniteProjectiveObj31 F) where
  hom A B := (actualKoszulCohsTable31 F).hom A.val B.val
  id A := (actualKoszulCohsTable31 F).id A.val
  m e := (actualKoszulCohsTable31 F).m e
  closed A := (actualKoszulCohsTable31 F).closed A.val
  unit x := (actualKoszulCohsTable31 F).unit x
  assoc e h x y z := (actualKoszulCohsTable31 F).assoc e h x y z
  leibniz e x y := (actualKoszulCohsTable31 F).leibniz e x y

#print axioms actualCohsTableComp_assoc31
#print axioms actualCohsTableComp_leibniz31
#print axioms actualKoszulCohsTable31
#print axioms actualKoszulFiniteProjectiveCohsTable31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
