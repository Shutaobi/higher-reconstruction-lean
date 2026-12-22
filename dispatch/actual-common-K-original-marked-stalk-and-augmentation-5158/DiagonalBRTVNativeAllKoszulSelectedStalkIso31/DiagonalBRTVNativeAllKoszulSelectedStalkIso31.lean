import HigherReconstruction.DiagonalBRTVNativeAllKoszulMarkedConeInvert31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31
import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31

/-! The same selected alpha from the original coker stalk to the
actual residue stalk is invertible already in the common dg
quotient's H⁰. Only the genuine native Tate cone is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory BoundedCoh BoundedQuotient KoszulBounded31 SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [Fintype I]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 4700

def nativeAllKoszulSelectedStalkIso31 (hF : F ≠ 0) :=
  let f := SYStalk.SelectedFirstLocalization.selectedArrow s h hb
  letI : IsIso ((nativeAllKoszulOrdinaryIngress31 s Q).map (nativeKoszulHom31 s f)) :=
    nativeAllKoszulOrdinaryIsIso_of_RperfectCone31 s Q f
      ((selectedPerfCone31_exact k s h hb).symm ▸ selectedNativeCone31_perfect_actual k s h hb hF)
  asIso ((nativeAllKoszulOrdinaryIngress31 s Q).map (nativeKoszulHom31 s f))

theorem nativeAllKoszulSelectedStalkIso_hom31 (hF : F ≠ 0) :
    (nativeAllKoszulSelectedStalkIso31 s Q h hb hF).hom =
      (nativeAllKoszulOrdinaryIngress31 s Q).map
        (nativeKoszulHom31 s (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)) := rfl

#print axioms nativeAllKoszulSelectedStalkIso31
#print axioms nativeAllKoszulSelectedStalkIso_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
