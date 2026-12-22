import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulAfterPerfComparison31
import HigherReconstruction.DiagonalBRTVActualWordHZeroEquivalence31
import HigherReconstruction.DiagonalBRTVActualKoszulSecondAffine31
import HigherReconstruction.DiagonalBRTVNativeWordShifts31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroEquivAllGrades31

/-! The real strict Word_R→Q_all map is an all-grade quasi-equivalence
under the exact named ordinary law for Q_all. The original affine
R/K comparison and actual integral shifts are the verified ones. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R

theorem nativeWordAllKoszulLeftHZero_isEquiv31 (a : Affine F)
    (h : NativeAllKoszulPublishedVerdier31 s Q) :
    (nativeWordAllKoszulLeftHZero31 s Q).IsEquivalence := by
  let U := nativeWordStandardHZeroFunctor31 k Kᵣ
  let P₀ := wordImageAfterPerf31 (R:=R) k
  let P := nativeWordAllKoszulSourceFromSecond31 (k:=k) (R:=R)
  let L := nativeWordAllKoszulLeftHZero31 s Q
  let E := (nativeAllKoszulOrdinaryExactEquiv31 s Q h).functor
  letI : U.IsEquivalence := nativeWordStandardHZeroFunctor_isEquivalence31 k Kᵣ
  letI : P₀.IsEquivalence := actualWordHZero_qPerf_isEquivalence31 k
  letI : P.IsEquivalence := inferInstanceAs ((P₀ ⋙ U).IsEquivalence)
  letI : (nativeKoszulAfterPerf31 s).IsEquivalence := Functor.isEquivalence_of_iso
    (eqToIso (nativeKoszulAfterPerfEquiv_affine_functor31 s a))
  letI : ((P ⋙ L) ⋙ E).IsEquivalence :=
    Functor.isEquivalence_of_iso (nativeWordAllKoszulAfterPerfComparison31 s Q h).symm
  letI : (P ⋙ L).IsEquivalence := Functor.isEquivalence_of_comp_right (P ⋙ L) E
  exact Functor.isEquivalence_of_comp_left P L

def nativeWordAllKoszulLeftQuasiEquiv31 (a : Affine F)
    (h : NativeAllKoszulPublishedVerdier31 s Q) :
    QuasiEquivalence (PointRecovery.Morita.Category.mk (BoundedCoh R) (nativeWordTable31 k Kᵣ))
      (PointRecovery.Morita.Category.mk (KoszulBounded31 F) Q.dg) :=
  (nativeWordAllKoszulStrict31 s Q).quasiEquivalence_of_HZeroEquiv31
    (nativeWordShifts_actual31 k Kᵣ) (nativeWordAllKoszulLeftHZero_isEquiv31 s Q a h)

#print axioms nativeWordAllKoszulLeftHZero_isEquiv31
#print axioms nativeWordAllKoszulLeftQuasiEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
