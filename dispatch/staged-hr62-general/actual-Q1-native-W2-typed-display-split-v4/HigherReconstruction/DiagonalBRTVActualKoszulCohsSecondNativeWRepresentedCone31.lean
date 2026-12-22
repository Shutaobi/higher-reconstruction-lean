import HigherReconstruction.DiagonalBRTVActualKoszulCohsQ1NativeRConeRepresentsWrapped31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectConeLabelInvariant31

/-! Actual inherited W₂ is the original R perfect label of any
represented cone of the same Q₁ arrow. The construction of the
representative and comparison of different cones are separate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4300

theorem actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31
    {A B Z : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0)
    (h : Q₁.dg.ConeOverClass31 (X:=A) (Y:=B) f Z) :
    actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁
      (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f) ↔
      nativeKoszulPerfectProjectiveLabel31 s Z := by
  let f' : (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ := f
  obtain ⟨w⟩ := actualKoszulCohsQ1NativeRConeDisplay_exists31 s Q₁ a h₁ f'
  exact (actualKoszulCohsQ1NativeRConeDisplay_perf_iff31 s Q₁ a h₁ w).trans
    (actualKoszulCohsSecondDrinfeldPerfectConeLabel_iff31 s Q₁ a h₁ f
      (actualKoszulCohsQ1NativeRConeDisplay_representsWrapped31 s Q₁ a h₁ w) h)

#print axioms actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
