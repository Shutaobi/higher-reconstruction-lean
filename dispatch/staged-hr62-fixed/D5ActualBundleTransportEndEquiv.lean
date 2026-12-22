import D5ActualBundleTransportRecoverMap
import D5ActualBundleTransportEndRingHom

/-! The End algebra after transport is precisely the End algebra
of the same original U. The equivalence is the originally specified
bundle transport on each endomorphism and hence on its marked vertex. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

def nativeActualTransportEndEquiv (ε : X ≅ Y) (U : Y.Modules) :
    End U ≃+* End ((nativeActualBundleTransportAlongIso ε).obj U) :=
  RingEquiv.ofBijective (nativeActualTransportEndHom ε U)
    ⟨nativeActualTransportEndHom_injective ε U, fun f =>
      ⟨nativeActualBundleTransportRecoverMap ε f, nativeActualBundleTransportRecoverMap_maps_back ε f⟩⟩

theorem nativeActualTransportEndEquiv_reads (ε : X ≅ Y) (U : Y.Modules) (f : End U) :
    nativeActualTransportEndEquiv ε U f = (nativeActualBundleTransportAlongIso ε).map f := rfl

#print axioms nativeActualTransportEndEquiv
#print axioms nativeActualTransportEndEquiv_reads
end HigherReconstruction.D5ActualAffine
end
