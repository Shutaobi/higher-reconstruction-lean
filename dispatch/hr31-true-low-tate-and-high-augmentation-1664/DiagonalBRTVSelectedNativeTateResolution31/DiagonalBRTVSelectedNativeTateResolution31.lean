import HigherReconstruction.DiagonalBRTVFoldTateActualExact31
import HigherReconstruction.DiagonalBRTVSelectedHighKernelQuasi31
import HigherReconstruction.DiagonalBRTVBoundedQuotientSelectedKernelResolution31

/-! The canonical selected augmentation has a concrete finite projective
kernel resolution in the native model. Hence its actual cone lies in
the perfect preimage and the already constructed two-sided native
word inverse applies. This is not a claim of a comparison with the
separately named original marked Hochschild model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "M₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R
local notation "Kₚ" => nativePerfectK31 R

theorem selectedNativeKernelResolution31_actual (hF : F ≠ 0) :
    ordinaryKernelFiniteResolution31 (s.comparison h hb) (selectedComparisonKernelFinite31 k s h hb) :=
  selectedHighKernelFiniteResolution31_of_low s h hb (selectedComparisonKernelFinite31 k s h hb)
    (pointLowTateExactNegative31_actual s hb hF) hF

theorem selectedNativeCone31_perfect_actual (hF : F ≠ 0) :
    nativePerfectK31 R (selectedNativeCone31 k s h hb) :=
  selectedNativeCone31_perfect_of_kernelResolution k s h hb (selectedNativeKernelResolution31_actual k s h hb hF)

theorem selectedWordHZero31_isIso_actual (hF : F ≠ 0) :
    IsIso (show (⟨object M₀⟩ : WordHZeroObj31 k Kₚ) ⟶ (⟨object N₀⟩ : WordHZeroObj31 k Kₚ) from
      selectedWordHZero31 k Kₚ s h hb) :=
  selectedWordHZero31_isIso_of_kernelResolution k s h hb (selectedNativeKernelResolution31_actual k s h hb hF)

theorem nativeKoszulPerfectConeInput31_actual : NativeKoszulPerfectConeInput31 k s := by
  intro _ hF h b hb
  exact selectedNativeCone31_perfect_actual k s h hb hF

#print axioms selectedNativeKernelResolution31_actual
#print axioms selectedNativeCone31_perfect_actual
#print axioms selectedWordHZero31_isIso_actual
#print axioms nativeKoszulPerfectConeInput31_actual
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
