import D5ActualKMOriginalSixChartCartanFlat
import D5ActualAtlasFiniteRingBaseFlat

/-! The literal six-chart atlas's actual structure sheaf section rings
are flat over its original Cartan projection. The localizations on the
same original chart are consequently flat without changing the base.
Identifying the finite chart intersections as those principal opens
is a separate geometrical assertion, not taken implicitly here. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalActualSixChartStructureRing_flat (q : Option (Fin 5)) :
    let W := originalActualSixChartOpen K q
    let R := chartRing W
    letI : Module (OriginalParameters K) R :=
      Module.compHom R (nativeActualOpenBaseScalar (nativeActualStructureBaseHom (originalActualSixToCartan K)) W)
    Module.Flat (OriginalParameters K) R := by
  letI := originalActualSixChartJ_open K q
  exact nativeActualChartStructureRing_flat (originalActualSixToCartan K) (originalActualSixChartJ K q)
    (originalActualSixCartanMap K q) (originalActualSixCartan_square K q) (originalActualSixChartRing_flat K q)

theorem originalActualSixChartPrincipalStructureRing_flat
    (q : Option (Fin 5)) (W : (literalSixChartScheme K).Opens)
    (d : originalActualSixChartRing K q) (sub : W ≤ originalActualSixChartOpen K q)
    (same : (originalActualSixChartJ K q) ⁻¹ᵁ W = PrimeSpectrum.basicOpen d) :
    let R := chartRing W
    letI : Module (OriginalParameters K) R :=
      Module.compHom R (nativeActualOpenBaseScalar (nativeActualStructureBaseHom (originalActualSixToCartan K)) W)
    Module.Flat (OriginalParameters K) R := by
  letI := originalActualSixChartJ_open K q
  exact nativeActualPrincipalStructureRing_flat (originalActualSixToCartan K) (originalActualSixChartJ K q)
    W d sub same (originalActualSixChartStructureRing_flat K q)

#print axioms originalActualSixChartStructureRing_flat
#print axioms originalActualSixChartPrincipalStructureRing_flat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
end
