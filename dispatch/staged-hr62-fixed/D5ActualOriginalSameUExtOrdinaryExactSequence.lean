import D5ActualOriginalSameUExtInclusionUniversalKernel
import D5ActualOriginalSameUExtQuotientEpi

/-! The actual original cocycle gives an ordinary short exact
self-extension of the very same T. This packages its kernel
universal property and epi without importing a derived comparison
or using a premise that its cochain is a coboundary. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

structure NativeActualModuleSelfExtension {X : Scheme.{u}} (U : X.Modules) where
  middle : X.Modules
  inclusion : U ⟶ middle
  quotient : middle ⟶ U
  mono_inclusion : Mono inclusion
  epi_quotient : Epi quotient
  comp_zero : inclusion ≫ quotient = 0
  kernel : ∀ (A : X.Modules) (f : A ⟶ middle), f ≫ quotient = 0 →
    ∃! l : A ⟶ U, l ≫ inclusion = f

def NativeActualModuleSelfExtension.Splits {X : Scheme.{u}} {U : X.Modules}
    (S : NativeActualModuleSelfExtension U) : Prop :=
  ∃ j : U ⟶ S.middle, j ≫ S.quotient = 𝟙 U

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

def nativeD5OriginalSameUExtOrdinaryExactSequence
    (closed : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0) :
    NativeActualModuleSelfExtension T where
  middle := nativeD5OriginalSameUExtTwistedKernel K T c
  inclusion := nativeD5OriginalSameUExtInclusion K T c
  quotient := nativeD5OriginalSameUExtQuotient K T c
  mono_inclusion := nativeD5OriginalSameUExtInclusion_mono K T c
  epi_quotient := nativeD5OriginalSameUExtQuotient_epi K T c closed
  comp_zero := nativeD5OriginalSameUExtInclusion_comp_quotient_zero K T c
  kernel _ := nativeD5OriginalSameUExtInclusion_existsUnique_kernelFactor K T c

#print axioms nativeD5OriginalSameUExtOrdinaryExactSequence
end HigherReconstruction.D5ActualAffine
end
