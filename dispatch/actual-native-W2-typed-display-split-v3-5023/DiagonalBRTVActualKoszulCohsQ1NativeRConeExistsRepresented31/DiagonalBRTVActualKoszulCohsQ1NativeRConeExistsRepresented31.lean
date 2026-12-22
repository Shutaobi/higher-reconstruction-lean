import HigherReconstruction.DiagonalBRTVActualKoszulCohsQ1NativeRConeDisplay31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstProjectiveInNumeratorCone31

/-! An arbitrary original Q₁ class admits a cone with exactly the
native R derived W read. A witness of a raw projective lift is
eliminated inside the proof, not exposed in a dependent theorem
head. -/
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

theorem actualKoszulCohsQ1NativeRConeDisplay_existsRepresented31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0) :
    ∃ Z : actualKoszulFiniteProjectiveObj31 F, Q₁.dg.ConeOverClass31 (X:=A) (Y:=B) f Z ∧
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁
        (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f) ↔
        nativeKoszulPerfectProjectiveLabel31 s Z) := by
  let f' : (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ := f
  obtain ⟨w⟩ := actualKoszulCohsQ1NativeRConeDisplay_exists31 s Q₁ a h₁ f'
  let r := w.resolved
  let g : r.left ⟶ r.right := r.arrow
  let Z := nativeKoszulProjectiveArrowCone31 r
  have hc := actualKoszulCohsFirstProjectiveIn_numeratorCone31 Q₁ g
  have hx : Q₁.dg.ConeOverClass31 (X:=A) (Y:=B) f Z :=
    Table.coneOverClass_of_arrowIso31 w.originalArrow hc
  exact ⟨Z,hx,actualKoszulCohsQ1NativeRConeDisplay_perf_iff31 s Q₁ a h₁ w⟩

#print axioms actualKoszulCohsQ1NativeRConeDisplay_existsRepresented31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
