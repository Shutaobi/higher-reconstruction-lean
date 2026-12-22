import HigherReconstruction.DiagonalBRTVNativeChainConeSourceDoubleQAcIso31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! A projective middle complex B supplies the actual projective display
of the literal cone of the signed second projection of Cone(f). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeChainConeSourceProjection_perfect31 {A B : BoundedCoh R}
    (f : A ⟶ B) (hB : NativeBoundedProjective31 B) :
    (perfectCone31 R) (actualNativeChainConeSourceProjection31 f) := by
  change FirstDerivedPerfect31 ((qAc R).obj (actualNativeChainConeSourceDouble31 f))
  exact ⟨nativeShift31 B 1, nativeShiftProjective31 1 hB,
    ⟨(actualNativeChainConeSourceDoubleQAcIso31 f).symm⟩⟩

#print axioms actualNativeChainConeSourceProjection_perfect31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
