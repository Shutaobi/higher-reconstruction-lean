import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphismLaws

/-! The three original cochain equations in a variable open. This
isolates their dependent carriers before taking the original top open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechDegreeTwoRepresentsOn
    {E : (literalSixChartScheme K).Modules}
    (P : NativeActualModuleInjectiveCokernelColumn E) (V : (literalSixChartScheme K).Opens)
    (z : chartSections V (cokernel P.2.1.f)) (c : NativeD5OriginalCechSectionSlots K E V 2) :
    Prop :=
  ∃ (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1),
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
      nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z ∧
    nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b ∧
    nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
      nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c

abbrev NativeD5OriginalCechLocalSectionSurjective
    (V : (literalSixChartScheme K).Opens)
    {M N : (literalSixChartScheme K).Modules} (q : M ⟶ N) (n : ℕ) : Prop :=
  ∀ s : Intersection 6 n,
    let W := nativeD5OriginalCechWindow K V s.val
    Function.Surjective (fun x : chartSections W M => q.val.app (op W) x)

#print axioms nativeD5OriginalCechDegreeTwoRepresentsOn
#print axioms NativeD5OriginalCechLocalSectionSurjective
end HigherReconstruction.D5ActualAffine
end
