import HigherReconstruction.DiagonalBRTVSYStalkKernelFiniteResolution31
import HigherReconstruction.DiagonalBRTVBoundedQuotientSelectedConePerfect31

/-! The numerical choice of a kernel is unnecessary: use the kernel of
the actual selected augmentation, finite by the existing Noetherianity
of the same hypersurface fibre. Only its finite-projective-resolution
certificate is a substantive input to this call site. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "M₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R
local notation "Kₚ" => nativePerfectK31 R

theorem selectedComparisonKernelFinite31 :
    Module.Finite R (LinearMap.ker (s.comparison h hb)) := by
  letI : IsNoetherianRing R := s.noetherian
  letI : Module.Finite R (M₀).M := (M₀).finite
  exact Module.Finite.of_injective (LinearMap.ker (s.comparison h hb)).subtype
    (LinearMap.ker (s.comparison h hb)).subtype_injective

theorem selectedNativeCone31_perfect_of_kernelResolution
    (res : ordinaryKernelFiniteResolution31 (s.comparison h hb) (selectedComparisonKernelFinite31 k s h hb)) :
    nativePerfectK31 R (selectedNativeCone31 k s h hb) :=
  ordinaryStalkCone31_perfect_of_finite_resolution (s.comparison h hb)
    (selectedComparisonKernelFinite31 k s h hb) (s.comparison_onto h hb) res

theorem selectedWordHZero31_isIso_of_kernelResolution
    (res : ordinaryKernelFiniteResolution31 (s.comparison h hb) (selectedComparisonKernelFinite31 k s h hb)) :
    IsIso (show (⟨object M₀⟩ : WordHZeroObj31 k Kₚ) ⟶ (⟨object N₀⟩ : WordHZeroObj31 k Kₚ) from
      selectedWordHZero31 k Kₚ s h hb) :=
  selectedWordHZero31_isIso_of_nativePerfect k s h hb
    (selectedNativeCone31_perfect_of_kernelResolution k s h hb res)

#print axioms selectedComparisonKernelFinite31
#print axioms selectedNativeCone31_perfect_of_kernelResolution
#print axioms selectedWordHZero31_isIso_of_kernelResolution
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
