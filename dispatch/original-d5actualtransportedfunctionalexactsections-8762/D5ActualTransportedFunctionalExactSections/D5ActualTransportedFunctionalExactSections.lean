import D5ActualFunctionalRankOneOnOpen
import D5ActualBundleStructureIsoAlongIso

/-! Read transport of an actual functional along a genuine scheme
isomorphism on the very same sections. The output coefficient
changes by the inverse of that exact open section RingEquiv. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {T : Y.Modules}

def nativeActualFunctionalTransportAlongIso (ε : X ≅ Y) (p : T ⟶ nativeStructureModule Y) :
    (nativeActualBundleTransportAlongIso ε).obj T ⟶ nativeStructureModule X :=
  (nativeActualBundleTransportAlongIso ε).map p ≫ (nativeActualBundleStructureIsoAlongIso ε).hom

theorem nativeActualFunctionalTransportAlongIso_reads (ε : X ≅ Y) (W : X.Opens)
    (p : T ⟶ nativeStructureModule Y)
    (x : chartSections W ((nativeActualBundleTransportAlongIso ε).obj T)) :
    nativeActualFunctionalAt W (nativeActualFunctionalTransportAlongIso ε p) x =
      (nativeActualIsoAppRingEquiv ε W).symm
        (nativeActualFunctionalAt (ε.inv ⁻¹ᵁ W) p x) :=
  rfl

theorem nativeActualTransportedSections_smul_reads (ε : X ≅ Y) (W : X.Opens)
    (a : chartRing W) (x : chartSections W ((nativeActualBundleTransportAlongIso ε).obj T)) :
    ((a • x : chartSections W ((nativeActualBundleTransportAlongIso ε).obj T)) :
      chartSections (ε.inv ⁻¹ᵁ W) T) =
      @SMul.smul (chartRing (ε.inv ⁻¹ᵁ W)) (chartSections (ε.inv ⁻¹ᵁ W) T)
        (inferInstanceAs (SMul (chartRing (ε.inv ⁻¹ᵁ W)) (chartSections (ε.inv ⁻¹ᵁ W) T)))
        (nativeActualIsoAppRingEquiv ε W a) x :=
  rfl

#print axioms nativeActualFunctionalTransportAlongIso
#print axioms nativeActualFunctionalTransportAlongIso_reads
#print axioms nativeActualTransportedSections_smul_reads
end HigherReconstruction.D5ActualAffine
end
