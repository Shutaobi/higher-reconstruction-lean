import D5ActualOriginalOldSameUEndDegreeTwoSecondCokernel
import D5ActualOriginalOldSameUEndDegreeTwoSignedRead

/-! Total degree two on the actual original End column. With vertical
sign (-1)^p in Čech degree p, the degree-one cochain (b,a) has boundary
(delta b, delta a - C(d₀)b, C(d₁)a). The two primitives are inputs;
this theorem is an ordinary section equality with unique second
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoSignedCokernel
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (hb : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c)
    (ha : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b) :
    ∃! z₂ : chartSections V (cokernel P.2.1.f),
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂ =
        nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a ∧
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
  have hG : ∃! z₂ : chartSections V (cokernel P.2.1.f),
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂ =
        nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a :=
    nativeD5OriginalOldSameUEnd_degreeTwoSecondCokernel_glue K U P V b a ha
  obtain ⟨z₂, hz₂, huniq⟩ := hG
  have hread := nativeD5OriginalOldSameUEnd_degreeTwoSignedCokernel_read
    K U P V c b a hb ha z₂ hz₂
  exact ⟨z₂, ⟨hz₂, hread⟩, fun w hw => huniq w hw.1⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoSignedCokernel
end HigherReconstruction.D5ActualAffine
end
