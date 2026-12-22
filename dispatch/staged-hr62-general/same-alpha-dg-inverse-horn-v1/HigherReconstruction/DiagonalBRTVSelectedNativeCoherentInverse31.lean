import HigherReconstruction.DiagonalBRTVNativeConeCoherentInverse31
import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31

/-! The native coherent inverse for the literal original augmentation,
using the verified perfectness of the exact selected Tate cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries BoundedQuotient SYStalk.StalkBounded
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable [IsLocalRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : DiagonalMixed.Splits F b)

def selectedNativeCoherentInverse31 (hF : F ≠ 0) :=
  nativeConeCoherentInverse31 k (nativePerfectK31 R)
    (ordinary (s.comparison h hb)).val (ordinary (s.comparison h hb)).property
    (selectedNativeCone31_perfect_actual k s h hb hF)

#print axioms selectedNativeCoherentInverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
