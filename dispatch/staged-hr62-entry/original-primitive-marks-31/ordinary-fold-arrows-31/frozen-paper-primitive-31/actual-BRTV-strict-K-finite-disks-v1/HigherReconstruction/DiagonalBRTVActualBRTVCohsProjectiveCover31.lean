import HigherReconstruction.DiagonalBRTVActualKoszulDiskProjectiveResolution31
import HigherReconstruction.DiagonalBRTVActualAmbientCartierBounds31

/-! The exact objectwise bounded finite-projective K(P,F) source
coverage used in the strict affine side of BRTV Lemma 2.33.
This yields a genuine original strict quasi-augmentation on every
bounded coherent K module represented by the native finite model,
not an identification of an arbitrary dg enhancement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I} (a : Affine F)

include a in
theorem actualBRTVCohsProjectiveCover31 (A : KoszulBounded31 F) :
    ∃ Q : KoszulBounded31 F, NativeBoundedProjective31 Q.base ∧
      ∃ q : Q ⟶ A, quasi31 F q := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  have h (i : ℤ) : FiniteQuotient.Recognition.Periodic.Bound (P k I) (Fintype.card I)
      (A.base.cochain.X i) := by
    letI : Module.Finite (P k I) (A.base.cochain.X i) := A.base.finiteTerm i
    exact Fibre.brtvRegularAmbientFiniteBound31 a (A.base.cochain.X i)
  exact actualKoszulProjectiveResolutionOfTermBound31 (Fintype.card I) A h

include a in
theorem actualBRTVCohsProjectiveCover_localized31 (A : KoszulBounded31 F) :
    ∃ Q : KoszulBounded31 F, NativeBoundedProjective31 Q.base ∧
      Nonempty ((q31 F).obj Q ≅ (q31 F).obj A) := by
  obtain ⟨Q,hQ,q,hq⟩ := actualBRTVCohsProjectiveCover31 a A
  letI : IsIso ((q31 F).map q) := q31_inverts q hq
  exact ⟨Q,hQ,⟨asIso ((q31 F).map q)⟩⟩

#print axioms actualBRTVCohsProjectiveCover31
#print axioms actualBRTVCohsProjectiveCover_localized31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
