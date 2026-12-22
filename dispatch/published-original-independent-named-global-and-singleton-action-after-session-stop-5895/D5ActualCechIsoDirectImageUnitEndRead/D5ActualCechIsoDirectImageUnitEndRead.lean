import D5ActualCechIsoDirectImageUnit
import D5ActualBundleTransportEndEquiv

/-! Reading the inverse End equivalence uses the literal direct-image
section unit in the direction from the native scheme to the fixed
published one. This is a local read on every open, not only Γ. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualDirectImageSectionUnit_reads_recoveredEnd
    (ε : X ≅ Y) (T : Y.Modules)
    (F : End ((nativeActualBundleTransportAlongIso ε).obj T))
    (W : X.Opens) (x : chartSections W ((nativeActualBundleTransportAlongIso ε).obj T)) :
    let u := nativeActualModuleDirectImageSectionUnit ε.inv T
    let f := (nativeActualTransportEndEquiv ε T).symm F
    evalLinear (ε.inv ⁻¹ᵁ W) T f (u.nat.app (op W) x) =
      u.nat.app (op W) (evalLinear W ((nativeActualBundleTransportAlongIso ε).obj T) F x) := by
  let U := (nativeActualBundleTransportAlongIso ε).obj T
  let f := (nativeActualTransportEndEquiv ε T).symm F
  have he : (nativeActualBundleTransportAlongIso ε).map f = F :=
    (nativeActualTransportEndEquiv_reads ε T f).symm.trans
      ((nativeActualTransportEndEquiv ε T).apply_symm_apply F)
  calc
    _ = evalLinear W U ((nativeActualBundleTransportAlongIso ε).map f) x :=
      (nativeActualTransportMap_reads_section ε f W x).symm
    _ = _ := congrArg (fun e : End U => evalLinear W U e x) he

#print axioms nativeActualDirectImageSectionUnit_reads_recoveredEnd
end HigherReconstruction.D5ActualAffine
end
