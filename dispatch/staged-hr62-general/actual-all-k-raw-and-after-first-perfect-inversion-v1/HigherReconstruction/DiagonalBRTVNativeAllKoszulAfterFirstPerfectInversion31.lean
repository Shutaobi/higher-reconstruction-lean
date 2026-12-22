import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryPerfectConeIsIso31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectConeRawImageEq31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryQuasiInverts31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryLocalization31

/-! The designated after-first functor already inverts the exact native
perfect denominator. Its acyclic input is the actual internal inversion;
no universal perfect localization law is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

include Q₁ a h₁ in
theorem nativeAllKoszulOrdinaryAfterFirst_perfectInverts31 :
    (nativeKoszulPerfectConeFamily31 s).IsInvertedBy
      (nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)) := by
  let W := nativeAllKoszulRawConePerfectDivisor31 s
  let hQ := nativeAllKoszulOrdinaryQuasiInverts31 s Q
  let J := nativeAllKoszulOrdinaryAfterFirst31 s Q hQ
  have hr : W.IsInvertedBy (nativeAllKoszulOrdinaryIngress31 s Q) := by
    intro A B g hg
    exact nativeAllKoszulOrdinaryPerfectConeIsIso31 s Q g hg
  have hf : q31 F ⋙ J = nativeAllKoszulOrdinaryIngress31 s Q :=
    nativeAllKoszulOrdinaryAfterFirst_fac31 s Q hQ
  have hc : W.IsInvertedBy (q31 F ⋙ J) := by
    rw [hf]
    exact hr
  have hm : (W.map (q31 F)).IsInvertedBy J :=
    (MorphismProperty.IsInvertedBy.map_iff W (q31 F) J).mpr hc
  have hW : nativeKoszulPerfectConeFamily31 s = W.map (q31 F) :=
    nativeAllKoszulPerfectFamily_eq_rawConeImage31 s Q₁ a h₁
  exact hW.symm ▸ hm

#print axioms nativeAllKoszulOrdinaryAfterFirst_perfectInverts31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
