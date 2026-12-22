import D5ActualOriginalOldSameUEndDegreeTwoCokernel
import D5ActualOriginalCechCokernelVerticalSign

/-! Total degree two on the actual original End column. With vertical
sign (-1)^p in Čech degree p, the degree-one cochain (b,a) has boundary
(delta b, delta a - C(d₀)b, C(d₁)a). The two primitives are inputs;
this theorem is an ordinary section equality for the supplied glued second
cokernel section, not a comparison to RΓ. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoSignedCokernel_read
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (hb : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c)
    (ha : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b)
    (z₂ : chartSections V (cokernel P.2.1.f))
    (hz₂ : nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂ =
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a) :
      (nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c,
        ((0 : NativeD5OriginalCechSectionSlots K P.2.1.J V 1),
          (0 : NativeD5OriginalCechSectionSlots K P.2.2.J V 0))) -
      (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b,
        (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a -
          nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b,
          nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a)) =
      ((0 : NativeD5OriginalCechSectionSlots K P.1.J V 2),
        ((0 : NativeD5OriginalCechSectionSlots K P.2.1.J V 1),
          nativeD5OriginalCechSectionAugmentation K P.2.2.J V
            (-(P.2.2.f.val.app (op V) z₂)))) := by
  let z₁ : NativeD5OriginalCechSectionSlots K (cokernel P.1.f) V 1 :=
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1 b
  have h₁ : nativeD5OriginalCechCochainsOnMorphism K P.2.1.f V 1 z₁ =
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a :=
    (nativeD5OriginalOldSameUEnd_degreeTwoFirstCokernel_verticalRead K U P V b).trans ha.symm
  have htail := nativeD5OriginalCechCokernelSingletonLifts_verticalSign K V
    P.2.1.f P.2.2.f z₁ a z₂ h₁ hz₂.symm
  have hfirst : nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c -
      nativeD5OriginalCechSectionDifferential K P.1.J V 1 b = 0 :=
    sub_eq_zero.mpr hb.symm
  have hmiddle : (0 : NativeD5OriginalCechSectionSlots K P.2.1.J V 1) -
      (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a -
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b) = 0 := by
    simp only [ha, sub_self]
  have hlast : (0 : NativeD5OriginalCechSectionSlots K P.2.2.J V 0) -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a =
    nativeD5OriginalCechSectionAugmentation K P.2.2.J V
      (-(P.2.2.f.val.app (op V) z₂)) :=
    congrArg (fun x : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 ×
      NativeD5OriginalCechSectionSlots K P.2.2.J V 0 => x.2) htail
  exact Prod.ext hfirst (Prod.ext hmiddle hlast)

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoSignedCokernel_read
end HigherReconstruction.D5ActualAffine
end
