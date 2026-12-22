import HigherReconstruction.DiagonalBRTVNativeProjectiveQAcHomOntoStacks0649_31
import HigherReconstruction.DiagonalBRTVNativeProjectiveAcyclicDescentGlobal31
import HigherReconstruction.DiagonalBRTVNativeProjectiveConeLiftOfTargetNullRows31

/-! The local native lifting statement consumed in the first
localization follows on the original cone of the given denominator. -/

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open CategoryTheory
open DiagonalTower (Chain)
open DiagonalEnriched (Acyclic)
open NativeProjectiveAcyclicDescent31 (globalHomRow31 globalHomRow_identity31)

universe u

theorem nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31
    (R : Type u) [CommRing R] : NativeBoundedProjectiveLiftStacks0649_31 R := by
  intro P A B hP s hs g
  let C : BoundedCoh R := chainCone31 s
  have hC : Acyclic C.cochain := (chainCone31_acyclic_iff s).2 hs
  let gCone : Chain P.cochain C.cochain := g ≫ actualNativeChainConeTargetInclusion31 s
  have hp (i : ℤ) : Module.Projective R (P.cochain.X i) := hP i
  let H : ∀ n : ℤ, P.cochain.X (n + 1) →ₗ[R] C.cochain.X n :=
    globalHomRow31 (P := P) (C := C.cochain) gCone hC hp
  exact actualNativeProjectiveConeLiftOfTargetNullRows31 s g H
    (globalHomRow_identity31 (P := P) (C := C.cochain) gCone hC hp)

#print axioms nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
