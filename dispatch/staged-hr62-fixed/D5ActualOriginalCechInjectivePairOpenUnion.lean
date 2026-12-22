import D5ActualModuleInjectiveOpenRestriction
import D5ActualOriginalCechStacksTupleAffine

/-! The literal degree-one open-union test in Stacks [0A36] on the
actual six-chart cover. This only checks the restriction-surjectivity
hypothesis for a given injective module sheaf, not the named vanishing
theorem or the existence of such a resolution. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechPairOpenUnion (S : Set (Fin 2 → Fin 6)) :
    (literalSixChartScheme K).Opens :=
  sSup ((fun t : Fin 2 → Fin 6 => nativeD5OriginalCechTupleOpen K t) '' S)

theorem nativeD5OriginalCechPairOpenUnion_injectiveRestriction_surjective
    (I : (literalSixChartScheme K).Modules) (hI : Injective I) (S : Set (Fin 2 → Fin 6)) :
    let V := nativeD5OriginalCechPairOpenUnion K S
    let f : V ⟶ (⊤ : (literalSixChartScheme K).Opens) := homOfLE le_top
    Function.Surjective (fun x : I.val.obj (op (⊤ : (literalSixChartScheme K).Opens)) =>
      (show I.val.obj (op V) from I.val.map f.op x)) :=
  nativeActualModuleInjective_openRestriction_surjective (homOfLE le_top) I hI

#print axioms nativeD5OriginalCechPairOpenUnion_injectiveRestriction_surjective
end HigherReconstruction.D5ActualAffine
end
