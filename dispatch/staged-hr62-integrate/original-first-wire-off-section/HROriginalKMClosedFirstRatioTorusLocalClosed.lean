import HROriginalKMClosedFirstRatioTorusNormalize
import HROriginalKMClosedFirstRatioCartesian
import HROriginalKMClosedFibreActualBranchLocalClosed
import HROriginalKMClosedVReducedSeparatedTorus

/-! The literal fifth-component restriction on each original V₀,V₁,V₄
chart is the separated Laurent factor, hence a quotient. The original
V₃ restriction is its other genuine translated polynomial factor. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMClosedVSpecialization HROriginalKMPrincipalRingScheme HROriginalKMNativeQuotientClosed
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

omit [CharZero K] in
private theorem closedFirstRatioPolyTorus_surjective (r : Fin 5) (hr : r=0 ∨ r=1 ∨ r=4) :
    Function.Surjective (closedVToTorusPoly K r) := by
  intro z
  let E := closedVReducedSeparatedTorusEquiv K r hr
  obtain ⟨P,hP⟩ := Ideal.Quotient.mk_surjective (E.symm z)
  refine ⟨P,?_⟩
  have h : E (closedVTorusFactorMk K (closedVReducedSeparatedBranch K r) P) = closedVToTorusPoly K r P :=
    closedVReducedSeparatedTorusEquiv_read K r hr P
  change Ideal.Quotient.mk _ P = E.symm z at hP
  change E (Ideal.Quotient.mk _ P) = closedVToTorusPoly K r P at h
  rw [hP, E.apply_symm_apply] at h
  exact h.symm

theorem closedFirstRatioFromV_surjective (r : Fin 5) (hr : r=0 ∨ r=1 ∨ r=4) :
    Function.Surjective (closedFirstRatioFromV K c i hi r) := by
  intro z
  obtain ⟨x,hx⟩ := closedVReferenceInvert_surjective K z
  obtain ⟨P,hP⟩ := closedFirstRatioPolyTorus_surjective K r hr x
  exact ⟨closedVActualPolynomialRead K c i hi r P,
    (closedFirstRatioFromV_poly K c i hi r P).trans ((congrArg (closedVReferenceInvert K) hP).trans hx)⟩

theorem closedFirstRatioTorusChartRead_surjective (r : Fin 5) (hr : r=0 ∨ r=1 ∨ r=4) :
    Function.Surjective (closedFirstRatioTorusChartRead K c i hi r) :=
  (closedOrdinaryLaurentToLine_surjective K).comp (closedFirstRatioFromV_surjective K c i hi r hr)

theorem closedFirstRatioTorusMap_nativeClosed (r : Fin 5) (hr : r=0 ∨ r=1 ∨ r=4) :
    Topology.IsClosedEmbedding (closedFirstRatioTorusMap K c i hi r).base ∧
      ∀ x, Function.Surjective ((closedFirstRatioTorusMap K c i hi r).stalkMap x).hom :=
  ⟨nativeSpec_surjection_closed _ _ (CommRingCat.ofHom (closedFirstRatioTorusChartRead K c i hi r))
    (closedFirstRatioTorusChartRead_surjective K c i hi r hr),
   nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom (closedFirstRatioTorusChartRead K c i hi r))
    (closedFirstRatioTorusChartRead_surjective K c i hi r hr)⟩

theorem closedFirstRatioVThree_nativeClosed :
    Topology.IsClosedEmbedding (closedFirstRatioVThreeMap K c i hi).base ∧
      ∀ x, Function.Surjective ((closedFirstRatioVThreeMap K c i hi).stalkMap x).hom := by
  let f := (closedOrdinaryPolynomialToLine K).comp (closedVActualTranslatedThree K c i hi)
  have hf : Function.Surjective f :=
    (closedOrdinaryPolynomialToLine_surjective K).comp (closedVActualTranslatedThree_surjective K c i hi)
  exact ⟨nativeSpec_surjection_closed _ _ (CommRingCat.ofHom f) hf,
    nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom f) hf⟩

#print axioms closedFirstRatioFromV_surjective
#print axioms closedFirstRatioTorusMap_nativeClosed
#print axioms closedFirstRatioVThree_nativeClosed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
