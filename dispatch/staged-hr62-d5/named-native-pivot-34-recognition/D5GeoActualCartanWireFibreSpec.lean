import D5GeoActualCartanWireSurfaceEquiv
import D5GeoActualCartanUniversalFibreSpec

/-! The fibre square is for the existing original Wire contraction
target and its existing Cartan projection, via the same-B quotient
equivalence. Both legs of the Cartesian square are explicit. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

def actualWireCartanFibreRead (i : K) (hi : i^2 = -1) (b : Vec K) :
    HROriginalWireBase.Surface K →+* ActualCartanFibreRing b :=
  (actualCartanFibreSpecialization b).comp (actualWireCartanSurfaceEquiv K i hi).toRingHom

theorem actualWireCartanFibre_isPushout (i : K) (hi : i^2 = -1) (b : Vec K) :
    IsPushout (CommRingCat.ofHom (originalBToSurface K)) (CommRingCat.ofHom (actualCartanParameterEval b))
      (CommRingCat.ofHom (actualWireCartanFibreRead K i hi b))
      (CommRingCat.ofHom (actualCartanFibreScalar b)) := by
  let e := actualWireCartanSurfaceEquiv K i hi
  refine (actualCartanUniversalFibre_isPushout b).of_iso
    (Iso.refl _) e.symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact actualWireCartanSurfaceEquiv_symm_originalB K i hi a
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change actualCartanFibreSpecialization b a = actualCartanFibreSpecialization b (e (e.symm a))
    rw [RingEquiv.apply_symm_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem actualWireCartanFibre_isPullback (i : K) (hi : i^2 = -1) (b : Vec K) :
    IsPullback (Spec.map (CommRingCat.ofHom (actualCartanFibreScalar b)))
      (Spec.map (CommRingCat.ofHom (actualWireCartanFibreRead K i hi b)))
      (Spec.map (CommRingCat.ofHom (actualCartanParameterEval b)))
      (Spec.map (CommRingCat.ofHom (originalBToSurface K))) :=
  nativeSpec_of_ring_pushout (actualWireCartanFibre_isPushout K i hi b)

#print axioms actualWireCartanFibre_isPushout
#print axioms actualWireCartanFibre_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
