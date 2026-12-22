import D5GeoKMUniversalFirstFullWireOverlapEquiv
import HROriginalKMWireBase
import HROriginalKMTwoChartMap

/-!
# Actual K–M first wire gluing over the common AC+BD hypersurface

The two affine charts are the original wire equation cuts. The overlap is
their whole original reciprocal open, with only U/V inverted. The two legs
into the glued scheme and the projection to the original hypersurface are
preserved as explicit Spec maps. This constructs the incidence scheme; its
identification with an ambient global graph-closure and the second step are
separate from this file.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWire

universe u

noncomputable section

open HROriginalWireBase

variable (K : Type u) [Field K]

def commonIso : Spec (.of (FullFirstVReciprocal K)) ≅ Spec (.of (FullFirstUReciprocal K)) where
  hom := Spec.map (actualFirstFullWireOverlapEquiv K).toCommRingCatIso.hom
  inv := Spec.map (actualFirstFullWireOverlapEquiv K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def uLeg : Spec (.of (FullFirstVReciprocal K)) ⟶ Spec (.of (FirstUProductCut K)) :=
  (commonIso K).hom ≫ Spec.map (CommRingCat.ofHom (fullFirstURead K))

def vLeg : Spec (.of (FullFirstVReciprocal K)) ⟶ Spec (.of (FirstVProductCut K)) :=
  Spec.map (CommRingCat.ofHom (fullFirstVRead K))

theorem uLeg_open : IsOpenImmersion (uLeg K) := by
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (fullFirstURead K))) :=
    IsOpenImmersion.of_isLocalization (S := FullFirstUReciprocal K) (fullFirstURatio K)
  unfold uLeg
  infer_instance

theorem vLeg_open : IsOpenImmersion (vLeg K) :=
  IsOpenImmersion.of_isLocalization (S := FullFirstVReciprocal K) (fullFirstVRatio K)

private theorem fullU_zero :
    ((actualFirstFullWireOverlapEquiv K).toRingHom.comp (fullFirstURawRead K)) (firstUProdF K) = 0 := by
  have hU : firstUProductCutRead K (firstUProdF K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (firstUProdF_mem_wire K)
  change actualFirstFullWireOverlapEquiv K
    (fullFirstURead K (firstUProductCutRead K (firstUProdF K))) = 0
  rw [hU, map_zero, map_zero]

private theorem fullV_zero : fullFirstVRawRead K (firstUProdF K) = 0 := by
  have hV : firstVProductCutRead K (firstUProdF K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (firstVProdF_mem_wire K)
  simp only [fullFirstVRawRead, RingHom.comp_apply, hV, map_zero]

theorem actual_common_base_ring :
    (actualFirstFullWireOverlapEquiv K).toRingHom.comp ((fullFirstURead K).comp (uRead K)) =
      (fullFirstVRead K).comp (vRead K) := by
  have hh := readSurface_eq_of_original_coordinates K
    ((actualFirstFullWireOverlapEquiv K).toRingHom.comp (fullFirstURawRead K))
    (fullFirstVRawRead K) (fullU_zero K) (fullV_zero K)
    (actualFirstFullWireOverlapEquiv_scalar K)
    (actualFirstFullWireOverlapEquiv_XY K false)
    (actualFirstFullWireOverlapEquiv_XY K true)
    (actualFirstFullWireOverlapEquiv_Z K)
    (actualFirstFullWireOverlapEquiv_root K)
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  have h₀ := DFunLike.congr_fun hh (Ideal.Quotient.mk (EquationIdeal K) a)
  simpa only [uRead, vRead, readSurface, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    fullFirstURawRead, fullFirstVRawRead] using h₀

theorem actual_common_base_scheme : uLeg K ≫ uProjection K = vLeg K ≫ vProjection K := by
  have hh : CommRingCat.ofHom (uRead K) ≫ CommRingCat.ofHom (fullFirstURead K) ≫
      (actualFirstFullWireOverlapEquiv K).toCommRingCatIso.hom =
      CommRingCat.ofHom (vRead K) ≫ CommRingCat.ofHom (fullFirstVRead K) := by
    simpa only [CommRingCat.ofHom_comp, Category.assoc] using
      congrArg (fun f : Surface K →+* FullFirstVReciprocal K => CommRingCat.ofHom f)
        (actual_common_base_ring K)
  simp only [uLeg, vLeg, uProjection, vProjection, commonIso, ← Spec.map_comp, hh]

attribute [local instance] uLeg_open vLeg_open

abbrev firstWire : Scheme.{u} := glued (uLeg K) (vLeg K)

def toOriginalHypersurface : firstWire K ⟶ Spec (.of (Surface K)) :=
  descend (uLeg K) (vLeg K) (uProjection K) (vProjection K) (actual_common_base_scheme K)

theorem projection_on_u :
    includeChart (uLeg K) (vLeg K) false ≫ toOriginalHypersurface K = uProjection K :=
  descend_left _ _ _ _ _

theorem projection_on_v :
    includeChart (uLeg K) (vLeg K) true ≫ toOriginalHypersurface K = vProjection K :=
  descend_right _ _ _ _ _

theorem original_first_cover (x : firstWire K) :
    ∃ b y, (includeChart (uLeg K) (vLeg K) b).base y = x :=
  charts_cover (uLeg K) (vLeg K) x

theorem original_first_cartesian :
    IsPullback (uLeg K) (vLeg K) (includeChart (uLeg K) (vLeg K) false)
      (includeChart (uLeg K) (vLeg K) true) :=
  exact_intersection _ _

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWire

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstWire

#print axioms uLeg_open
#print axioms vLeg_open
#print axioms actual_common_base_ring
#print axioms actual_common_base_scheme
#print axioms projection_on_u
#print axioms projection_on_v
#print axioms original_first_cover
#print axioms original_first_cartesian
