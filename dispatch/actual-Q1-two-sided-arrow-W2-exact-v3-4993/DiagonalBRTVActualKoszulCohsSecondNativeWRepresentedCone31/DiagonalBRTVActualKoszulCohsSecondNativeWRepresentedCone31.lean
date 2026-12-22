import HigherReconstruction.DiagonalBRTVActualKoszulCohsQ1NativeRConeDisplay31
import HigherReconstruction.DiagonalBRTVConeOverClassArrowIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectConeLabelInvariant31

/-! The inherited second W is exactly the condition that the same
first-quotient class has a represented cone with the original
R-perfect label. Start from a real projective R-derived cone,
display over f by the actual two-sided arrow iso, then compare any
other represented cone by uniqueness. -/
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
  let r := w.resolved
  let p : r.left ⟶ r.right := r.arrow
  let C := nativeKoszulProjectiveArrowCone31 r
  have hf : Q₁.dg.ConeOverClass31
      (show Q₁.dg.Hom r.left r.right 0 from (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁).map p) C :=
    actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31 Q₁ p
  have ee : actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁ =
      actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁ :=
    actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31 Q₁
  have ep : (show Q₁.dg.Hom r.left r.right 0 from (actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁).map p) =
      (show Q₁.dg.Hom r.left r.right 0 from (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q₁).map p) :=
    eq_of_heq (Functor.hcongr_hom ee p)
  have hh : Q₁.dg.ConeOverClass31 (X:=A) (Y:=B) f C :=
    Table.coneOverClass_of_arrowIso31 w.originalArrow (ep.symm ▸ hf)
  exact (actualKoszulCohsQ1NativeRConeDisplay_perf_iff31 s Q₁ a h₁ w).trans
    (actualKoszulCohsSecondDrinfeldPerfectConeLabel_iff31 s Q₁ a h₁ f hh h)

#print axioms actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
