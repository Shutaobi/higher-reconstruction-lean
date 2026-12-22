import D5GeoKMUniversalFirstActualVWholeBClosure
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The schematic closure of the first v-wire's actual D(B) evaluation
is isomorphic over the literal original v=1 affine product ambient to
the whole old v-chart. Neither P_v nor U is inverted on this chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal AlgebraicGeometry CategoryTheory
universe u
variable (K : Type u) [Field K] [CharZero K]

def firstVWholeOriginalClosureSpecIso :
    Spec (.of (OldVChart K)) ≅ Spec (.of (FirstVWholeBClosure K)) where
  hom := Spec.map (firstVWholeBClosureEquiv K).toCommRingCatIso.hom
  inv := Spec.map (firstVWholeBClosureEquiv K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

/-- The actual ambient projection commutes with the closure chart
identification on every ambient element. -/
theorem firstVWholeOriginalClosure_over_ambient :
    (firstVWholeOriginalClosureSpecIso K).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (firstVWholeBDenseRead K)))) =
      Spec.map (CommRingCat.ofHom (firstVRawToOldV K)) := by
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (firstVWholeBDenseRead K))) ≫
      (firstVWholeBClosureEquiv K).toCommRingCatIso.hom =
        CommRingCat.ofHom (firstVRawToOldV K) := by
    ext a
    exact firstVWholeBClosureRead_mk K a
  change Spec.map (firstVWholeBClosureEquiv K).toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (firstVWholeBDenseRead K)))) = _
  rw [← Spec.map_comp, h]

#print axioms firstVWholeOriginalClosureSpecIso
#print axioms firstVWholeOriginalClosure_over_ambient

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
