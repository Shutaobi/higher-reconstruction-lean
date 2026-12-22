import D5ActualOriginalCechMeetEndLift
import D5ActualAffineMeetEndReadInjective
import D5ActualMeetInsideEndReadAlgebra

/-! The two checked section-read directions give a genuine algebra
equivalence on a nonempty actual original face. The forward function
is the original same-T read, not an abstract End equivalence. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechMeetEndRead_injective
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    Function.Injective (fun f : nativeD5OriginalCechCoefficientSheaf K T s ⟶
      nativeD5OriginalCechCoefficientSheaf K T s => nativeActualMeetInsideEndRead W W le_rfl T f) := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let W := nativeAtlasFiniteIntersection U s
  let d := nativeD5OriginalFiniteFaceSpecPresentation K s hs
  letI : IsOpenImmersion d.incl := d.isOpen
  have same : d.incl.opensRange = W := nativeD5OriginalFiniteFaceSpecPresentation_opensRange K s hs
  have Wpoint : NativeActualTPointwiseSplit T W :=
    (point hs.choose).onSubopen (nativeAtlasFiniteIntersection_le U hs.choose_spec)
  have jpoint : NativeActualTPointwiseSplit T d.incl.opensRange := same.symm ▸ Wpoint
  let P (V : (literalSixChartScheme K).Opens) : Prop :=
    Function.Injective (fun f : nativeActualMeetCoefficientSheaf V T ⟶
      nativeActualMeetCoefficientSheaf V T => nativeActualMeetInsideEndRead V V le_rfl T f)
  have localInj : P d.incl.opensRange := nativeActualMeetEndRead_injective_of_chartLocalizations
    (nativeActualPointwiseChartSectionLocalizations d.incl T jpoint)
  change P W
  exact same ▸ localInj

variable {B : Type u} [CommRing B]

def nativeD5OriginalCechMeetEndAlgEquiv
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let U := nativeD5OriginalSixOrderedAtlas K
    let W := nativeAtlasFiniteIntersection U s
    let C := nativeD5OriginalCechCoefficientSheaf K T s
    letI : Algebra B (End C) := nativeActualGlobalEndBaseAlgebra a C
    letI : Algebra B (NativeActualCechEndSlot U T s) := nativeActualEndOnOpenBaseAlgebra a W T
    End C ≃ₐ[B] NativeActualCechEndSlot U T s := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let W := nativeAtlasFiniteIntersection U s
  let C := nativeD5OriginalCechCoefficientSheaf K T s
  letI : Algebra B (End C) := nativeActualGlobalEndBaseAlgebra a C
  letI : Algebra B (NativeActualCechEndSlot U T s) := nativeActualEndOnOpenBaseAlgebra a W T
  let f : End C →ₐ[B] NativeActualCechEndSlot U T s :=
    nativeActualMeetInsideEndReadAlg a W W le_rfl T
  exact AlgEquiv.ofBijective f ⟨nativeD5OriginalCechMeetEndRead_injective K T point s hs,
    nativeD5OriginalCechMeetEndRead_surjective K T point s hs⟩

theorem nativeD5OriginalCechMeetEndAlgEquiv_apply
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    (s : Finset (Fin 6)) (hs : s.Nonempty) (f : End (nativeD5OriginalCechCoefficientSheaf K T s)) :
    let U := nativeD5OriginalSixOrderedAtlas K
    let W := nativeAtlasFiniteIntersection U s
    letI : Algebra B (End (nativeD5OriginalCechCoefficientSheaf K T s)) :=
      nativeActualGlobalEndBaseAlgebra a (nativeD5OriginalCechCoefficientSheaf K T s)
    letI : Algebra B (NativeActualCechEndSlot U T s) := nativeActualEndOnOpenBaseAlgebra a W T
    nativeD5OriginalCechMeetEndAlgEquiv K a T point s hs f =
      nativeActualMeetInsideEndRead W W le_rfl T f :=
  rfl

#print axioms nativeD5OriginalCechMeetEndRead_injective
#print axioms nativeD5OriginalCechMeetEndAlgEquiv
#print axioms nativeD5OriginalCechMeetEndAlgEquiv_apply
end HigherReconstruction.D5ActualAffine
end
