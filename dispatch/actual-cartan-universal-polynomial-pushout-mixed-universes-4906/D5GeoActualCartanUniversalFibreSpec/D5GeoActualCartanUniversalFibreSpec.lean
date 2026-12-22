import D5GeoActualCartanUniversalFibrePushout
import HROriginalKMNativeSpecPushout

/-! The actual Cartan hypersurface has the literal H_b quotient as
its scheme-theoretic fibre over the marked parameter point b. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
universe u
variable {K : Type u} [Field K]

theorem actualCartanUniversalFibre_isPullback (b : Vec K) :
    IsPullback (Spec.map (CommRingCat.ofHom (actualCartanFibreScalar b)))
      (Spec.map (CommRingCat.ofHom (actualCartanFibreSpecialization b)))
      (Spec.map (CommRingCat.ofHom (actualCartanParameterEval b)))
      (Spec.map (CommRingCat.ofHom (actualCartanUniversalScalar :
        ActualCartanParameterRing K →+* ActualCartanUniversalRing K))) :=
  nativeSpec_of_ring_pushout (actualCartanUniversalFibre_isPushout b)

#print axioms actualCartanUniversalFibre_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
