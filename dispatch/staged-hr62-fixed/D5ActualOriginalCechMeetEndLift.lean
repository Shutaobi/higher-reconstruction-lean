import D5ActualOriginalFiniteFaceSpecPresentation
import D5ActualPointwiseChartMeetEndLift

/-! Any section End on the literal original nonempty face W_s is
induced by a genuine end of the same T meet coefficient. The Spec
chosen here is its original principal-product immersion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechMeetEndRead_surjective
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
    Function.Surjective (fun f : nativeD5OriginalCechCoefficientSheaf K T s ⟶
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
    Function.Surjective (fun f : nativeActualMeetCoefficientSheaf V T ⟶
      nativeActualMeetCoefficientSheaf V T => nativeActualMeetInsideEndRead V V le_rfl T f)
  have localLift : P d.incl.opensRange :=
    nativeActualMeetEndRead_surjective_of_pointwiseSpec d.incl T jpoint
  change P W
  exact same ▸ localLift

#print axioms nativeD5OriginalCechMeetEndRead_surjective
end HigherReconstruction.D5ActualAffine
end
