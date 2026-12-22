import D5GeoKMOriginalPrincipalPairEpi
import D5GeoKMOriginalSixCompletedNativePairFstNatural

/-! Each of the 36 actual native pair restrictions is epic by the
already-checked principal-open and canonical comparison, not by
assuming schematic density after completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

open HigherReconstruction.D5Contact.HROriginalPrincipalPairEpi
theorem originalSixCompletedTensorPairFst_epi (a b : Option (Fin 5)) :
    Epi (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a b i.1 i.2)) :=
  principalPairEpi (originalSixCompletedPairFstDen K c a b i.1 i.2)
    (originalSixCompletedPairFstMap K c a b i.1 i.2)
    (originalSixCompletedPairFstPrincipalEquiv K c a b i.1 i.2)
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K c a b i.1 i.2))

theorem originalSixCompletedNativePairFst_epi (a b : Option (Fin 5)) :
    Epi (originalSixCompletedNativePairFst c i a b) := by
  constructor
  intro T f g w
  letI := originalSixCompletedTensorPairFst_epi c i a b
  apply (cancel_epi (originalSixCompletedNativePairIso c i a b).hom).mp
  apply (cancel_epi (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a b i.1 i.2))).mp
  rw [← Category.assoc, ← Category.assoc, ← originalSixCompletedNativePairFst_natural,
    Category.assoc, Category.assoc, w]

#print axioms originalSixCompletedTensorPairFst_epi
#print axioms originalSixCompletedNativePairFst_epi
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
