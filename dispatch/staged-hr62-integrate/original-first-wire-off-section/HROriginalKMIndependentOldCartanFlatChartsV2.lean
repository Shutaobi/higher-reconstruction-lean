import HROriginalKMPublishedIndependentArcOverCartan
import D5ActualKMOriginalSixChartCartanFlat
import D5ActualIndependentOldWireSixCover

/-! Source flatness data for the exact independent old Cartan projection:
reuse the existing six independent inclusions and the already proved
original chart flatness. No statement about flatness of the disk map. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentCartan

open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMOriginalCartanBase HROriginalSecondSixthCartanFlat
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev independentOldCartanChartScalar (a : Option (Fin 5)) :
    CommRingCat.of (OriginalParameters K) ⟶ originalSixChartRing K a :=
  originalActualSixCartanMap K a

theorem independentOldCartanChart_reads (a : Option (Fin 5)) :
    independentOldWireSixIncl K a ≫ independentOldRawToCartan K =
      Spec.map (independentOldCartanChartScalar K a) := by
  change (originalActualSixChartJ K a ≫ (nativeToIndependentOldRawIso K).hom) ≫
    independentOldRawToCartan K = Spec.map (originalActualSixCartanMap K a)
  rw [Category.assoc, nativeToIndependentOldRaw_reads_Cartan]
  exact originalActualSixCartan_square K a

theorem independentOldCartanChart_flat (a : Option (Fin 5)) :
    let A := originalSixChartRing K a
    letI : Module (OriginalParameters K) A := Module.compHom A (independentOldCartanChartScalar K a).hom
    Module.Flat (OriginalParameters K) A :=
  originalActualSixChartRing_flat K a

#print axioms independentOldCartanChart_reads
#print axioms independentOldCartanChart_flat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentCartan
