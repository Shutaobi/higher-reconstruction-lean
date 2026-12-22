import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedProjectedCurved31

/-! An exact even total Fold map commuting with the same curved differential is an actual closed arrow of the literal framed MF. Both parity compatibilities are required explicitly. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

variable {A B : actualKoszulFiniteProjectiveObj31 F}
variable (v : foldTotalCarrier31 A.val →ₗ[P k I] foldTotalCarrier31 B.val)
variable (h : (foldTotalCurved31 B.val).comp v = v.comp (foldTotalCurved31 A.val))
variable (h₀ : (foldParityProject31 B.val 0).comp v = v.comp (foldParityProject31 A.val 0))
variable (h₁ : (foldParityProject31 B.val 1).comp v = v.comp (foldParityProject31 A.val 1))

def actualCohsFoldEvenClosedCycle31 :
    (Z2.literal (algebraMap k (P k I)) F).dg.ZMap (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B) 0 := by
  let φ := algebraMap k (P k I)
  let L := (Z2.literal φ F).dg
  let z : (L.hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B)).X 0 :=
    ⟨foldFramedEvenRaw31 A.property B.property v,foldFramedEvenRaw_grade31 A.property B.property v⟩
  refine ⟨z,?_⟩
  apply Subtype.ext
  change Z2.raw φ ((L.hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B)).d 0 z) = 0
  refine (Z2.entry_d (f:=F) (q:=actualCohsFoldLabel31 A) (r':=actualCohsFoldLabel31 B) φ z).trans ?_
  change (foldFramedFactor31 B.val B.property).D * foldFramedEvenRaw31 A.property B.property v -
    DiagonalWeights.twist 0 (foldFramedEvenRaw31 A.property B.property v * (foldFramedFactor31 A.val A.property).D) = 0
  rw [show ∀ x, DiagonalWeights.twist 0 x = x from fun _ => rfl,
    foldFramedEvenDCommute31 A.property B.property v h h₀ h₁,sub_self]

theorem actualCohsFoldEvenClosedCycle_raw31 :
    Z2.raw (algebraMap k (P k I)) (actualCohsFoldEvenClosedCycle31 (A:=A) (B:=B) v h h₀ h₁).val =
      foldFramedEvenRaw31 A.property B.property v := rfl

#print axioms actualCohsFoldEvenClosedCycle31
#print axioms actualCohsFoldEvenClosedCycle_raw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
