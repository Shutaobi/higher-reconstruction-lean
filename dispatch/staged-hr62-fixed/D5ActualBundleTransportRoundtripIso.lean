import D5ActualBundleTransportRoundtripSections
import D5ActualModuleIsoOfSectionBijective

/-! The original bundle's actual round-trip unit under the two
specified inverse scheme maps is an ordinary module-sheaf
isomorphism. Its forward arrow is precisely the given unit,
not an object chosen merely from equality of End rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X Y : Scheme.{u}}

def nativeActualBundleTransportRoundtripIso (ε : X ≅ Y) (U : Y.Modules) :
    U ≅ ((nativeActualBundleTransportAlongIso ε) ⋙ (nativeActualBundleTransportAlongIso ε.symm)).obj U :=
  nativeActualModuleIsoOfSectionBijective (nativeActualBundleTransportRoundtripArrow ε U)
    (fun V => nativeActualBundleTransportRoundtripArrow_bijective ε U V.unop)

theorem nativeActualBundleTransportRoundtripIso_hom (ε : X ≅ Y) (U : Y.Modules) :
    (nativeActualBundleTransportRoundtripIso ε U).hom =
      (nativeActualBundleTransportIsoUnit ε U).toDirectImageHom :=
  rfl

#print axioms nativeActualBundleTransportRoundtripIso
#print axioms nativeActualBundleTransportRoundtripIso_hom
end HigherReconstruction.D5ActualAffine
end
