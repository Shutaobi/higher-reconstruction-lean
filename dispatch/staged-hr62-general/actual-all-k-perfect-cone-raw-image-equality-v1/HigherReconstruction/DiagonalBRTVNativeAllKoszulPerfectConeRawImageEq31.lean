import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectConeRoofImage31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFamilyArrowIso31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawPerfectConeCriterion31

/-! Reverse inclusion for the exact raw perfect-cone image. A strict
numerator with perfect signed cone remains in the native divisor under
its actual derived Arrow iso. Combine with the separate roof inclusion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

include Q₁ a h₁ in
theorem nativeAllKoszulRawConeImage_le_perfectFamily31 :
    (nativeAllKoszulRawConePerfectDivisor31 s).map (q31 F) ≤ nativeKoszulPerfectConeFamily31 s := by
  intro X Y x
  rintro ⟨A, B, g, hg, ⟨e⟩⟩
  have hcone : nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 g) := hg
  have hp : nativeKoszulPerfectConeFamily31 s ((q31 F).map g) :=
    (nativeAllKoszulPerfectFamily_on_raw31 s Q₁ a h₁ g).mpr hcone
  exact (nativeKoszulPerfectFamily_arrowIso_iff31 s e).mp hp

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_eq_rawConeImage31 :
    nativeKoszulPerfectConeFamily31 s = (nativeAllKoszulRawConePerfectDivisor31 s).map (q31 F) :=
  le_antisymm (nativeAllKoszulPerfectFamily_le_rawConeImage31 s Q₁ a h₁)
    (nativeAllKoszulRawConeImage_le_perfectFamily31 s Q₁ a h₁)

#print axioms nativeAllKoszulRawConeImage_le_perfectFamily31
#print axioms nativeAllKoszulPerfectFamily_eq_rawConeImage31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
