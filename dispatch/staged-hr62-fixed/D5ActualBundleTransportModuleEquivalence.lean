import D5ActualBundleTransportRoundtripNaturality
import Mathlib.CategoryTheory.Equivalence

/-! The actual module transport along one specified scheme iso is
an equivalence with the actual reverse transport. Both directions
keep their original module functor, not merely their End algebra. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

def nativeActualBundleTransportModuleEquivalence (ε : X ≅ Y) : Y.Modules ≌ X.Modules :=
  Equivalence.mk' (nativeActualBundleTransportAlongIso ε) (nativeActualBundleTransportAlongIso ε.symm)
    (nativeActualBundleTransportRoundtripNatIso ε) (nativeActualBundleTransportRoundtripNatIso ε.symm).symm

theorem nativeActualBundleTransportModuleEquivalence_functor (ε : X ≅ Y) :
    (nativeActualBundleTransportModuleEquivalence ε).functor = nativeActualBundleTransportAlongIso ε :=
  rfl

theorem nativeActualBundleTransportModuleEquivalence_inverse (ε : X ≅ Y) :
    (nativeActualBundleTransportModuleEquivalence ε).inverse = nativeActualBundleTransportAlongIso ε.symm :=
  rfl

#print axioms nativeActualBundleTransportModuleEquivalence
#print axioms nativeActualBundleTransportModuleEquivalence_functor
#print axioms nativeActualBundleTransportModuleEquivalence_inverse
end HigherReconstruction.D5ActualAffine
end
