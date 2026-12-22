import D5ActualOriginalCechTotDegreeTwoTerms
import D5ActualOriginalCechSectionDifferentialSquare

/-! The two mixed cancellations in the actual ordered total square.
Each closes in its own sheaf's actual slots, using the existing
signed horizontal square and the literal vertical composition. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechSectionDifferential_square_apply
    (M : (literalSixChartScheme K).Modules) (n : ℕ)
    (x : NativeD5OriginalCechSectionSlots K M V n) :
    nativeD5OriginalCechSectionDifferential K M V (n + 1)
      (nativeD5OriginalCechSectionDifferential K M V n x) = 0 :=
  DFunLike.congr_fun (nativeD5OriginalCechSectionDifferential_square K M V n) x

theorem nativeD5OriginalCechCochainsOnMorphism_comp_eq_zero
    {M N L : (literalSixChartScheme K).Modules}
    (f : M ⟶ N) (g : N ⟶ L) (h : f ≫ g = 0) (n : ℕ)
    (x : NativeD5OriginalCechSectionSlots K M V n) :
    nativeD5OriginalCechCochainsOnMorphism K g V n
      (nativeD5OriginalCechCochainsOnMorphism K f V n x) = 0 := by
  rw [← nativeD5OriginalCechCochainsOnMorphism_comp, h,
    nativeD5OriginalCechCochainsOnMorphism_zero]

variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)

theorem nativeD5OriginalCechTotSquare_mixedLeft
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0) :
    nativeD5OriginalCechSectionDifferential K P.2.1.J V 1
        (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a -
          nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b) +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2
        (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b) = 0 := by
  have hn := nativeD5OriginalCechCochainsOnMorphism_differential K P.d₀ V 1 b
  have hh := nativeD5OriginalCechSectionDifferential_square_apply K V P.2.1.J 0 a
  rw [map_sub, hh, ← hn, zero_sub, neg_add_cancel]

theorem nativeD5OriginalCechTotSquare_mixedRight
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0) :
    nativeD5OriginalCechSectionDifferential K P.2.2.J V 0
        (nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a) -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1
        (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a -
          nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b) = 0 := by
  have hn := nativeD5OriginalCechCochainsOnMorphism_differential K P.d₁ V 0 a
  have hv := nativeD5OriginalCechCochainsOnMorphism_comp_eq_zero K V
    P.d₀ P.d₁ P.d₀_comp_d₁_zero 1 b
  rw [map_sub, ← hn, hv, sub_zero, sub_self]

#print axioms nativeD5OriginalCechSectionDifferential_square_apply
#print axioms nativeD5OriginalCechCochainsOnMorphism_comp_eq_zero
#print axioms nativeD5OriginalCechTotSquare_mixedLeft
#print axioms nativeD5OriginalCechTotSquare_mixedRight
end HigherReconstruction.D5ActualAffine
end
