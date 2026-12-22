import HigherReconstruction.DiagonalBRTVCWOmegaMarkedBiInverse31
import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! Apply the native Tate resolution to precisely the selected original
arrow, now in the actual singular Yoneda H⁰. The comparison required
from Chen--Wang Proposition 7.3 is still an explicit hypothesis. This
leaf does not identify the native Word category with a marked model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
open DiagonalClasses (H onH)
open SYStalk.StalkBounded (object)
open SYStalk.BoundedSingularHom (cochain)
open SYStalk.BoundedSingularPre (preFullChain)
open SYStalk.BoundedSingularPostStage (postFullChain31)
open SYStalk.SelectedFirstLocalization (selectedArrow)
open SYStalk.SourceKernelStage31 (CW73KernelPreInput31 singularUnit31 stalkTheta31_biinverse_of_resolution)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "M₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R

theorem selectedCWSingularTheta31_biinverse (hF : F ≠ 0)
    (hM : CW73KernelPreInput31 k (s.comparison h hb) (selectedComparisonKernelFinite31 k s h hb) M₀)
    (hN : CW73KernelPreInput31 k (s.comparison h hb) (selectedComparisonKernelFinite31 k s h hb) N₀) :
    ∃! x : H (cochain k (object N₀) (object M₀)) 0,
      onH (preFullChain k (A:=object M₀) (B:=object N₀) (C:=object M₀) (selectedArrow s h hb)) 0 x =
        singularUnit31 k (object M₀) ∧
      onH (postFullChain31 k (A:=object N₀) (B:=object M₀) (C:=object N₀) (selectedArrow s h hb)) 0 x =
        singularUnit31 k (object N₀) :=
  stalkTheta31_biinverse_of_resolution k (s.comparison h hb) (selectedComparisonKernelFinite31 k s h hb)
    (s.comparison_onto h hb) (selectedNativeKernelResolution31_actual k s h hb hF) hM hN

#print axioms selectedCWSingularTheta31_biinverse
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
