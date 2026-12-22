import HigherReconstruction.DiagonalBRTVSecondDrinfeldStrictDirectInvert31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirect31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldHZero31

/-! The actual sized Q₂ ingress inverts the genuine strict numerator
whenever its own native K cone is one of the exact perfect labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)

omit [Fintype I] in
theorem actualKoszulCohsSecondDrinfeldStrictNumeratorIsIso31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)
    (hZ : nativeKoszulPerfectProjectiveLabel31 s (actualKoszulCohsProjectiveCone31 f)) :
    IsIso ((actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁ ⋙
      actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).map f) := by
  let c : (actualKoszulFiniteProjectiveCohsTable31 F).Test A B (actualKoszulCohsProjectiveCone31 f) :=
    actualKoszulCohsProjectiveConeTest31 f
  unfold actualKoszulCohsFirstDrinfeldLiftStrictDirect31 actualKoszulCohsSecondDrinfeldHZeroIngress31
  exact TableHomLift31.secondDrinfeldStrictDirectIsIso31
    (L:=actualKoszulFiniteProjectiveCohsTable31 F) (C:=actualKoszulFiniteProjectiveObj31 F)
    (X:=A) (Y:=B) (Z:=actualKoszulCohsProjectiveCone31 f) Q₁.ingress Q₂ id
      (fun {_ _} g => actualCohsFoldSourceStrictCycle31 g) (fun _ => rfl)
      (fun {_ _ _} g t => actualKoszulCohsSourceStrictCycle_comp31 g t)
      f c (actualKoszulCohsProjectiveConeTest_f31 f) (actualKoszulCohsProjectiveConeMatrix31 f) hZ

#print axioms actualKoszulCohsSecondDrinfeldStrictNumeratorIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
