import D5ActualOriginalEndCechTopCohTwoClass
import D5ActualOriginalOldSameUEndDegreeTwoReverseRepresentative

/-! Choose a closed cochain of the actual End sheaf over the original
top cover. The sign is fixed by the signed degree-two comparison:
an argument z for the right section quotient uses the witness over -z.
The two affine local surjectivities are explicit inputs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev nativeD5OriginalOldSameUEndDegreeTwoTopOpen : (literalSixChartScheme K).Opens := ⊤

local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K

private def degreeTwoRepresentsOn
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

variable (U : (independentOldRawScheme K).Modules)

abbrev nativeD5OriginalOldSameUEndTopBundleTwo : (literalSixChartScheme K).Modules :=
  (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U

local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U

local instance : CommRing (chartRing V₀) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op V₀) : Type u) from inferInstance

abbrev NativeD5OriginalOldSameUEndTopCycleTwo :=
  LinearMap.ker (nativeD5OriginalEndSheafTopDifferential K T₀ 2)

abbrev NativeD5OriginalCechTopLocalSectionSurjective
    {M N : (literalSixChartScheme K).Modules} (q : M ⟶ N) (n : ℕ) : Prop :=
  ∀ s : Intersection 6 n,
    let W := nativeD5OriginalCechWindow K V₀ s.val
    Function.Surjective (fun x : chartSections W M => q.val.app (op W) x)

variable (P : NativeActualModuleInjectiveCokernelColumn (nativeActualMeetEndModuleSheaf T₀))

def nativeD5OriginalOldSameUEndDegreeTwoRepresents
    (z : chartSections V₀ (cokernel P.2.1.f)) (c : NativeD5OriginalOldSameUEndTopCycleTwo K U) :
    Prop :=
  degreeTwoRepresentsOn K P V₀ z c.val

variable (singletons : NativeD5OriginalCechTopLocalSectionSurjective K
  (M := P.2.1.J) (N := cokernel P.2.1.f) (cokernel.π P.2.1.f) 0)
variable (pairs : NativeD5OriginalCechTopLocalSectionSurjective K
  (M := P.1.J) (N := cokernel P.1.f) (cokernel.π P.1.f) 1)

theorem nativeD5OriginalOldSameUEnd_degreeTwoRepresented
    (z : chartSections V₀ (cokernel P.2.1.f)) :
    ∃ c : NativeD5OriginalOldSameUEndTopCycleTwo K U,
      nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z c := by
  have h := nativeD5OriginalOldSameUEnd_degreeTwoReverseRepresentative K U P V₀ z singletons pairs
  obtain ⟨a, b, c, ha, hb, hc, hz⟩ := h
  let x : NativeD5OriginalOldSameUEndTopCycleTwo K U := ⟨c, hz⟩
  exact ⟨x, a, b, ha, hb, hc⟩

def nativeD5OriginalOldSameUEndDegreeTwoChosenSignedCycle
    (z : chartSections V₀ (cokernel P.2.1.f)) :
    NativeD5OriginalOldSameUEndTopCycleTwo K U :=
  Classical.choose (nativeD5OriginalOldSameUEnd_degreeTwoRepresented K U P singletons pairs (-z))

theorem nativeD5OriginalOldSameUEnd_degreeTwoChosenSignedCycle_spec
    (z : chartSections V₀ (cokernel P.2.1.f)) :
    nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P (-z)
      (nativeD5OriginalOldSameUEndDegreeTwoChosenSignedCycle K U P singletons pairs z) :=
  Classical.choose_spec (nativeD5OriginalOldSameUEnd_degreeTwoRepresented K U P singletons pairs (-z))

def nativeD5OriginalOldSameUEndDegreeTwoSignedClassOfSection
    (z : chartSections V₀ (cokernel P.2.1.f)) :
    nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1 :=
  nativeD5OriginalEndCechTopCohTwoClass K T₀
    (nativeD5OriginalOldSameUEndDegreeTwoChosenSignedCycle K U P singletons pairs z)

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoRepresented
#print axioms nativeD5OriginalOldSameUEnd_degreeTwoChosenSignedCycle_spec
end HigherReconstruction.D5ActualAffine
end
