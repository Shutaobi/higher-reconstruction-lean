import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The positive homogeneous source read of the very same literal cone
is the actual degree-zero chain projection to the specified shift,
followed by the degree-one shift identification. No new cone or
alternative suspension is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeChainConeSourceOut_viaShiftProjection31 {A B : BoundedCoh R}
    (g : A ⟶ B) :
    let v := ofChain (A:=A) (B:=B) g
    compose (nativeShiftOut31 A 1)
      (ofChain (A:=chainCone31 g) (B:=nativeShift31 A 1)
        (actualNativeChainConeSourceProjection31 g)).val =
      NativeCone31.sourceOut v.val v.property := by
  funext i
  apply LinearMap.ext
  rintro ⟨b,a⟩
  rw [compose_eval]
  let read : A.cochain.X (i+1) → A.cochain.X (i+1) := fun w =>
    castComponent A (compDegree i 0 1) (castComponent A (target_eq i 1).symm w)
  change read ((show Chain (chainCone31 g).cochain (nativeShift31 A 1).cochain from
    actualNativeChainConeSourceProjection31 g).app i (b,a)) = a
  exact (congrArg read (actualNativeChainConeSourceProjection_app31 g i b a)).trans
    (castComponent_trans A (target_eq i 1).symm (compDegree i 0 1) a)

#print axioms actualNativeChainConeSourceOut_viaShiftProjection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
