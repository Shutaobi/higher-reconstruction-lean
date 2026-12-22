import HigherReconstruction.DiagonalBRTVActualKoszulDerivedFaith31
import HigherReconstruction.DiagonalBRTVActualKoszulDerivedFull31
import HigherReconstruction.DiagonalBRTVActualKoszulDerivedEss31

/-! Equivalence of precisely the original native bounded R-derived
and bounded strict K(P,F)-derived categories, through the same
coefficient restriction functor. The Cartier and Noetherian
hypotheses are explicit; no abstract equivalence is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [IsDomain (P k I)] [IsNoetherianRing (P k I)] (hF : F ≠ 0)

include hF in
theorem nativeKoszulDerived_isEquivalence_actual31 : (nativeKoszulDerived31 s).IsEquivalence where
  faithful := nativeKoszulDerived_faithful31 s hF
  full := nativeKoszulDerived_full31 s hF
  essSurj := nativeKoszulDerived_essSurj31 s hF

#print axioms nativeKoszulDerived_isEquivalence_actual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
