import D5ActualContractionGammaHomNaturality
import D5ActualSectionsEndFaceComposition
import HROriginalKMPrincipalRingScheme
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual closed-point quotient of the chart ring of the
same f and same U, and its radical-quotient leg. When U is affine,
these are the chart rings of the ordinary and reduced closed fibres.
This constructs local objects and the residue square, not a global
Scheme fibre, an affine cover, or a comparison to P¹. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
universe u

abbrev NativeSameFClosedResidueRing (R : CommRingCat.{u}) [IsLocalRing R] : Type u :=
  R ⧸ IsLocalRing.maximalIdeal R

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U : X.Opens)

local instance nativeSameFClosedFibreChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

abbrev nativeSameFClosedFibreChartScalar : R →+* chartRing U :=
  nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) U

abbrev nativeSameFClosedFibreChartIdeal : Ideal (chartRing U) :=
  (IsLocalRing.maximalIdeal R).map (nativeSameFClosedFibreChartScalar f U)

abbrev NativeSameFClosedFibreChartRing :=
  chartRing U ⧸ nativeSameFClosedFibreChartIdeal f U

private abbrev nativeSameFClosedFibreChartRadicalIdeal : Ideal (chartRing U) :=
  Ideal.radical (R := (chartRing U : Type u)) (nativeSameFClosedFibreChartIdeal f U)

abbrev NativeSameFReducedClosedFibreChartRing : Type u :=
  (chartRing U : Type u) ⧸ nativeSameFClosedFibreChartRadicalIdeal f U

def nativeSameFClosedFibreChartResidueRead :
    NativeSameFClosedResidueRing R →+* NativeSameFClosedFibreChartRing f U :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
    ((Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U)).comp
      (nativeSameFClosedFibreChartScalar f U))
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem (nativeSameFClosedFibreChartScalar f U) h))

def nativeSameFClosedFibreChartReductionRead :
    NativeSameFClosedFibreChartRing f U →+* NativeSameFReducedClosedFibreChartRing f U :=
  Ideal.Quotient.factor
    (show nativeSameFClosedFibreChartIdeal f U ≤ nativeSameFClosedFibreChartRadicalIdeal f U from
      Ideal.le_radical)

theorem nativeSameFClosedFibreChartReductionRead_mk (x : chartRing U) :
    nativeSameFClosedFibreChartReductionRead f U (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk (nativeSameFClosedFibreChartRadicalIdeal f U) x :=
  rfl

theorem nativeSameFClosedFibreChartResidueSquare :
    exactSpecMap (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U)) ≫
        exactSpecMap (nativeSameFClosedFibreChartScalar f U) =
      exactSpecMap (nativeSameFClosedFibreChartResidueRead f U) ≫
        exactSpecMap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) := by
  have same : (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U)).comp
        (nativeSameFClosedFibreChartScalar f U) =
      (nativeSameFClosedFibreChartResidueRead f U).comp
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) := by
    apply RingHom.ext
    intro x
    rfl
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, same]

#print axioms nativeSameFClosedFibreChartResidueRead
#print axioms nativeSameFClosedFibreChartReductionRead_mk
#print axioms nativeSameFClosedFibreChartResidueSquare
end HigherReconstruction.D5ActualAffine
end
