import D5ActualOriginalCechTotDegreeThreeTerms

/-! Read the three coordinates of the literal D₁ separately. These
reads leave the original module products opaque in downstream proofs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotDOne_first (w : NativeD5OriginalCechTotDegreeOne K P V) :
    (nativeD5OriginalCechTotDifferentialOne K P V w).1 =
      nativeD5OriginalCechSectionDifferential K P.1.J V 1 w.1 :=
  congrArg (fun z : NativeD5OriginalCechTotDegreeTwo K P V => z.1)
    (nativeD5OriginalCechTotDifferentialOne_apply K P V w)

theorem nativeD5OriginalCechTotDOne_middle (w : NativeD5OriginalCechTotDegreeOne K P V) :
    (nativeD5OriginalCechTotDifferentialOne K P V w).2.1 =
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 w.2 -
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 w.1 :=
  congrArg (fun z : NativeD5OriginalCechTotDegreeTwo K P V => z.2.1)
    (nativeD5OriginalCechTotDifferentialOne_apply K P V w)

theorem nativeD5OriginalCechTotDOne_last (w : NativeD5OriginalCechTotDegreeOne K P V) :
    (nativeD5OriginalCechTotDifferentialOne K P V w).2.2 =
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 w.2 :=
  congrArg (fun z : NativeD5OriginalCechTotDegreeTwo K P V => z.2.2)
    (nativeD5OriginalCechTotDifferentialOne_apply K P V w)

#print axioms nativeD5OriginalCechTotDOne_first
#print axioms nativeD5OriginalCechTotDOne_middle
#print axioms nativeD5OriginalCechTotDOne_last
end HigherReconstruction.D5ActualAffine
end
