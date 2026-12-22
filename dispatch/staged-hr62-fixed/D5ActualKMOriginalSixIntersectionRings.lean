import D5ActualKMOriginalSixPairPrincipal
import D5ActualKMOriginalSixChartStructureFlat
import D5ActualAtlasFiniteAffineIntersections

/-! The actual finite nonempty intersections of the literal six-chart
cover are affine over the same X. Their literal global structure
sections are flat for the same original Cartan structure map. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HigherReconstruction.D5ActualAffine
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalActualSixIntersection_affineIso
    (s : Finset (Option (Fin 5))) {i : Option (Fin 5)} (hi : i ∈ s) :
    Spec (CommRingCat.of (Localization.Away (∏ j ∈ s, originalActualSixPairDenominator K i j))) ≅
      (literalSixChartScheme K).restrict (Opens.isOpenEmbedding (nativeAtlasFiniteIntersection (originalActualSixChartOpen K) s)) := by
  letI := originalActualSixChartJ_open K i
  exact nativeActualFiniteIntersectionIso (originalActualSixChartOpen K) s hi (originalActualSixChartJ K i)
    rfl (originalActualSixPairDenominator K i) (fun j _ => originalActualSixPair_principal K i j)

theorem originalActualSixIntersection_affineIso_overOriginal
    (s : Finset (Option (Fin 5))) {i : Option (Fin 5)} (hi : i ∈ s) :
    (originalActualSixIntersection_affineIso K s hi).hom ≫
      (literalSixChartScheme K).ofRestrict (Opens.isOpenEmbedding (nativeAtlasFiniteIntersection (originalActualSixChartOpen K) s)) =
        nativeSpecPrincipalImmersion (originalActualSixChartRing K i)
          (∏ j ∈ s, originalActualSixPairDenominator K i j) ≫ originalActualSixChartJ K i := by
  letI := originalActualSixChartJ_open K i
  exact nativeActualFiniteIntersectionIso_overOriginal (originalActualSixChartOpen K) s hi
    (originalActualSixChartJ K i) rfl (originalActualSixPairDenominator K i)
    (fun j _ => originalActualSixPair_principal K i j)

theorem originalActualSixIntersectionStructureRing_flat
    (s : Finset (Option (Fin 5))) (hs : s.Nonempty) :
    let W := nativeAtlasFiniteIntersection (originalActualSixChartOpen K) s
    let R := (literalSixChartScheme K).presheaf.obj (op W)
    letI : Module (OriginalParameters K) R :=
      Module.compHom R (nativeActualOpenBaseScalar (nativeActualStructureBaseHom (originalActualSixToCartan K)) W)
    Module.Flat (OriginalParameters K) R := by
  obtain ⟨i,hi⟩ := hs
  letI := originalActualSixChartJ_open K i
  exact nativeActualFiniteIntersectionStructureRing_flat
    (originalActualSixToCartan K) (originalActualSixChartOpen K) s hi (originalActualSixChartJ K i) rfl
    (originalActualSixPairDenominator K i) (fun j _ => originalActualSixPair_principal K i j)
    (originalActualSixCartanMap K i) (originalActualSixCartan_square K i) (originalActualSixChartRing_flat K i)

#print axioms originalActualSixIntersection_affineIso
#print axioms originalActualSixIntersection_affineIso_overOriginal
#print axioms originalActualSixIntersectionStructureRing_flat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
end
