import D5ActualBundleTransportIsoUnit
import D5ActualBundleTransportEndEquiv

/-! The actual scheme identification's canonical bundle unit
intertwines every original endomorphism of the specified U,
already on sections of any actual original open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualBundleTransportIsoUnit_reads_end
    (ε : X ≅ Y) (U : Y.Modules) (W : Y.Opens) (f : End U) (x : chartSections W U) :
    let F := nativeActualBundleTransportAlongIso ε
    evalLinear (ε.hom ⁻¹ᵁ W) (F.obj U) (F.map f)
      ((nativeActualBundleTransportIsoUnit ε U).nat.app (op W) x) =
    (nativeActualBundleTransportIsoUnit ε U).nat.app (op W) (evalLinear W U f x) := by
  let F := nativeActualBundleTransportAlongIso ε
  let V := ε.inv ⁻¹ᵁ (ε.hom ⁻¹ᵁ W)
  let a : op W ⟶ op V := (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε W))).op
  change evalLinear (ε.hom ⁻¹ᵁ W) (F.obj U) (F.map f) (U.val.presheaf.map a x) =
    U.val.presheaf.map a (evalLinear W U f x)
  have e := nativeActualTransportMap_reads_section ε f (ε.hom ⁻¹ᵁ W) (U.val.presheaf.map a x)
  exact e.trans (PresheafOfModules.naturality_apply f.val a x).symm

#print axioms nativeActualBundleTransportIsoUnit_reads_end
end HigherReconstruction.D5ActualAffine
end
