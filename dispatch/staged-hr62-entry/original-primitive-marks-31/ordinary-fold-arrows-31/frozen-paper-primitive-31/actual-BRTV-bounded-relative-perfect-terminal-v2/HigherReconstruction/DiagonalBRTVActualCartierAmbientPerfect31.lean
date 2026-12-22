import HigherReconstruction.DiagonalBRTVActualAmbientCartierBounds31
import HigherReconstruction.DiagonalBRTVNativeBoundedDiskResolution31

/-! The exact coefficient restriction of every actual coherent
bounded R-complex has a genuine native bounded-projective resolution
over its original regular ambient P. This is the perfectness
needed for the relative/absolute Cartier comparison, and asserts
neither a dg comparison nor its compatibility with Coker. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)

include a in
theorem actualCartierAmbientResolution31 (A : BoundedCoh R) :
    ∃ Q : BoundedCoh (P k I), NativeBoundedProjective31 Q ∧
      ∃ f : Q ⟶ restrictNativeBounded31 s A, (quasiIso (P k I)) f := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  exact nativeBoundedProjectiveResolutionOfTermBound31 (Fintype.card I)
    (restrictNativeBounded31 s A) (brtvAmbientRestriction_term_bound31 s a A)

include a in
theorem actualCartierAmbientPerfect31 (A : BoundedCoh R) :
    nativePerfectK31 (P k I) (restrictNativeBounded31 s A) := by
  obtain ⟨Q,hQ,f,hf⟩ := actualCartierAmbientResolution31 s a A
  exact nativePerfectK31_of_quasi_from_projective hQ f hf

#print axioms actualCartierAmbientResolution31
#print axioms actualCartierAmbientPerfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
