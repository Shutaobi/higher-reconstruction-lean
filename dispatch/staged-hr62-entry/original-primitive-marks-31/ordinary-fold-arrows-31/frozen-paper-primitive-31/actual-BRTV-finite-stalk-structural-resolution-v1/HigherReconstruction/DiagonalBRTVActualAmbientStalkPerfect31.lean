import HigherReconstruction.DiagonalBRTVActualAmbientCartierBounds31
import HigherReconstruction.DiagonalBRTVStalkFreeBoundResolution31

/-! Genuine ambient perfect resolutions of every actual restricted
coherent stalk. This applies to the identical scalar quotient π, not
only to the matrix-entry cokernels with an MCM hypothesis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)

theorem actualAmbientStalkResolution31 (M : Coh R) :
    ∃ Q : BoundedCoh (P k I), NativeBoundedProjective31 Q ∧
      ∃ f : Q ⟶ object (brtvAmbientCoherent31 s M), (quasiIso (P k I)) f := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  exact actualStalkResolution_of_freeBound31 _ (brtvAmbientCoherent31 s M)
    (brtvAmbientCoherent_bound31 s a M)

theorem actualAmbientStalkPerfect31 (M : Coh R) :
    nativePerfectK31 (P k I) (object (brtvAmbientCoherent31 s M)) := by
  obtain ⟨Q,hQ,f,hf⟩ := actualAmbientStalkResolution31 s a M
  exact nativePerfectK31_of_quasi_from_projective hQ f hf

#print axioms actualAmbientStalkResolution31
#print axioms actualAmbientStalkPerfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
