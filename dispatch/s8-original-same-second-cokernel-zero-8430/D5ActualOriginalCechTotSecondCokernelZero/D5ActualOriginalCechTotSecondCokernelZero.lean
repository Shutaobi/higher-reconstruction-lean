import D5ActualOriginalCechTotDegreeTwoTerms
import D5ActualModuleMonoSectionInjectivity

/-! Cancel the literal third presentation's monomorphism on each
original singleton. Thus a zero I₂ vertical image already has zero
Q₂ quotient image, without a surjectivity or acyclicity premise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechSecondCokernelZero_of_vertical_zero
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (h : nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a = 0) :
    nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a = 0 := by
  let q := cokernel.π P.2.1.f
  let m : cokernel P.2.1.f ⟶ P.2.2.J := P.2.2.f
  letI : Mono m := P.2.2.mono
  let y : NativeD5OriginalCechSectionSlots K (cokernel P.2.1.f) V 0 :=
    nativeD5OriginalCechCochainsOnMorphism K q V 0 a
  have hM : nativeD5OriginalCechCochainsOnMorphism K m V 0 y = 0 :=
    (nativeD5OriginalCechCochainsOnMorphism_comp K V q m 0 a).symm.trans h
  change y = 0
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  let v : chartSections W (cokernel P.2.1.f) := y s
  have hv : m.val.app (op W) v = 0 :=
    (nativeD5OriginalCechCoefficientOnMorphism_read K m V s.val v).symm.trans (congrFun hM s)
  exact nativeActualModuleMono_sectionInjective m (op W)
    (hv.trans ((m.val.app (op W)).hom.map_zero).symm)

#print axioms nativeD5OriginalCechSecondCokernelZero_of_vertical_zero
end HigherReconstruction.D5ActualAffine
end
