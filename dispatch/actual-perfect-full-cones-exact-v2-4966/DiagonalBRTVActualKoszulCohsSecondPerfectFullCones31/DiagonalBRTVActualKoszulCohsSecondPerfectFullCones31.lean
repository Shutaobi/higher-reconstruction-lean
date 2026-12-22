import HigherReconstruction.DiagonalBRTVNativeDerivedPerfectConesOfProjectiveMaps31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftQuotientPre31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectLabelsExact31

/-! For the same sized Q₁ and the exact same R-perfect labels, arrows
between perfect endpoints have perfect represented cones after the
actual cone criterion. Restrict the actual ambient Yoneda test to
this full subcategory without replacing its label or arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

theorem actualKoszulCohsSecondNativeW_of_PerfectEndpoints31
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R)
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0)
    (hA : nativeKoszulPerfectProjectiveLabel31 s A)
    (hB : nativeKoszulPerfectProjectiveLabel31 s B) :
    actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁
      (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f) := by
  rw [actualKoszulCohsSecondDrinfeldNativeW_eq_cone31 s Q₁ a h₁]
  exact nativeDerivedCone_perfect_of_endpoints_and_ProjectiveHomOnto31 hMap
    ((actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁).functor.map
      (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f))
    ((actualKoszulCohsSecondDrinfeldPerfectLabel_iff31 s Q₁ a h₁ A).mp hA)
    ((actualKoszulCohsSecondDrinfeldPerfectLabel_iff31 s Q₁ a h₁ B).mp hB)

theorem actualKoszulCohsSecondPerfectFullCones_of_ProjectiveHomOnto31
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R)
    (hCone : ∀ {A B Z : actualKoszulFiniteProjectiveObj31 F} (f : Q₁.dg.Hom A B 0),
      Q₁.dg.ConeOverClass31 f Z →
      actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁
        (show (⟨A⟩ : Table.OriginalHZeroObj31 Q₁.dg) ⟶ ⟨B⟩ from f) →
      nativeKoszulPerfectProjectiveLabel31 s Z) :
    (Q₁.dg.full
      (fun A : Subtype (nativeKoszulPerfectProjectiveLabel31 s) => A.val)).Cones := by
  intro A B f
  let f₀ : Q₁.dg.ZMap A.val B.val 0 := f
  obtain ⟨Z,c,e,hc⟩ := actualKoszulCohsFirstDrinfeldLiftCones31 Q₁ a h₁ A.val B.val f₀
  have hx : Q₁.dg.ConeOverClass31 (Table.degreeZero f₀) Z :=
    (Table.coneOverClass31_hasCone f₀ Z).mpr ⟨c,e,hc⟩
  have hw := actualKoszulCohsSecondNativeW_of_PerfectEndpoints31 s Q₁ a h₁ hMap
    (Table.degreeZero f₀) A.property B.property
  exact ⟨⟨Z,hCone (Table.degreeZero f₀) hx hw⟩,⟨c.f,c.i,c.h,c.dh⟩,e,fun T => hc T.val⟩

#print axioms actualKoszulCohsSecondNativeW_of_PerfectEndpoints31
#print axioms actualKoszulCohsSecondPerfectFullCones_of_ProjectiveHomOnto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
