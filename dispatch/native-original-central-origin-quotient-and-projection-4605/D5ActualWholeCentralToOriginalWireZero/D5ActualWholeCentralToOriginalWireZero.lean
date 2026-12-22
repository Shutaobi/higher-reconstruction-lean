import D5ActualOriginalWireZeroCartanPushout
import D5ActualWholeCentralOverOriginalWire

/-! The actual completed whole central surface maps through the
literal zero-Cartan quotient of the original Wire. Both comparison
maps are the same compositions as in the checked actual pullback. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalPublishedCentralCut HROriginalKMSixCompletedCartesian
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalWireArcEquation HROriginalKMPrincipalRingScheme
open Moment.Transfer.GeometryMap.Reduction
universe u
variable {K : Type u} [Field K] [CharZero K]

def originalWireZeroToWholeCentralRing (c i : K) (hi : i ^ 2 = -1) :
    OriginalWireZeroCartanRing K →+* centralRing K :=
  Ideal.Quotient.lift (originalWireZeroCartanIdeal K) (originalWireToWholeCentral c i hi) (by
    have le : originalWireZeroCartanIdeal K ≤ RingHom.ker (originalWireToWholeCentral c i hi) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact RingHom.mem_ker.mpr (originalWireToWholeCentral_reads_b c i hi j)
    exact fun x hx => le hx)

theorem originalWireZeroToWholeCentralRing_reads (c i : K) (hi : i ^ 2 = -1) :
    (originalWireZeroToWholeCentralRing c i hi).comp (originalWireZeroCartanQuotient K) =
      originalWireToWholeCentral c i hi :=
  RingHom.ext (fun _ => rfl)

theorem wholeCentralOriginalWireMap_reads_ring (c i : K) (hi : i ^ 2 = -1) :
    publishedCompletedCentralBaseMap K c ≫
      originalSixCompletedAdicMap K c ≫ exactSpecMap (wireToAffineArc c i hi) =
    exactSpecMap (originalWireToWholeCentral c i hi) := by
  simp only [publishedCompletedCentralBaseMap, originalSixCompletedAdicMap, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalWireToWholeCentral, RingHom.comp_assoc]

theorem wholeCentralOriginalWireMap_factors_through_origin (c i : K) (hi : i ^ 2 = -1) :
    publishedCompletedCentralBaseMap K c ≫
      originalSixCompletedAdicMap K c ≫ exactSpecMap (wireToAffineArc c i hi) =
    exactSpecMap (originalWireZeroToWholeCentralRing c i hi) ≫ exactSpecMap (originalWireZeroCartanQuotient K) := by
  rw [wholeCentralOriginalWireMap_reads_ring]
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalWireZeroToWholeCentralRing_reads]

theorem publishedWholeCentral_overWire_through_origin (c i : K) (hi : i ^ 2 = -1) :
    IsPullback (publishedWholeCentralToOld K c i hi) (publishedCompletedCentralSurface_toCentral K c i hi)
      (independentOldRawWireProjection K)
      (exactSpecMap (originalWireZeroToWholeCentralRing c i hi) ≫ exactSpecMap (originalWireZeroCartanQuotient K)) := by
  rw [← wholeCentralOriginalWireMap_factors_through_origin]
  exact publishedWholeCentral_overWire_isPullback K c i hi

#print axioms originalWireZeroToWholeCentralRing_reads
#print axioms wholeCentralOriginalWireMap_reads_ring
#print axioms wholeCentralOriginalWireMap_factors_through_origin
#print axioms publishedWholeCentral_overWire_through_origin
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
