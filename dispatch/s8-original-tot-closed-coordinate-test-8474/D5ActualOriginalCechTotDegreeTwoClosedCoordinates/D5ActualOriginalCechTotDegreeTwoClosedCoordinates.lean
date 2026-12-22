import D5ActualOriginalCechTotDegreeThreeTerms

/-! A typed, pointwise test for closedness under the actual signed
outgoing total map. Products are discharged before elaborating the
original section maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private theorem originalTotFour_zero {A B C D : Type*} [Zero A] [Zero B] [Zero C] [Zero D]
    {a : A} {b : B} {c : C} {d : D}
    (ha : a = 0) (hb : b = 0) (hc : c = 0) (hd : d = 0) :
    (a,b,c,d) = (0 : A × B × C × D) :=
  Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotDifferentialTwo_zero_of_coordinates
    (w : NativeD5OriginalCechTotDegreeTwo K P V)
    (h₀ : nativeD5OriginalCechSectionDifferential K P.1.J V 2 w.1 = 0)
    (h₁ : nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 w.2.1 +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 w.1 = 0)
    (h₂ : nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 w.2.2 -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1 w.2.1 = 0)
    (h₃ : nativeD5OriginalCechCochainsOnMorphism K (P.secondCokernelTail next).d₁ V 0 w.2.2 = 0) :
    nativeD5OriginalCechTotDifferentialTwo K P next V w = 0 :=
  (nativeD5OriginalCechTotDifferentialTwo_apply K P next V w).trans
    (originalTotFour_zero h₀ h₁ h₂ h₃)

#print axioms nativeD5OriginalCechTotDifferentialTwo_zero_of_coordinates
end HigherReconstruction.D5ActualAffine
end
