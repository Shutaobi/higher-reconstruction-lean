import D5ActualAtlasLocalEndMeetLift
import D5ActualAtlasChartPrincipalEndGlueNatural
import D5ActualPointwiseSectionsOnChartPrincipal

/-! The principal reads of this actual chart come from its own
pointwise retracts of T. The strict ordinary End lift is glued
on that same principal basis and then realized in C_W(T). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

def nativeActualPointwiseChartSectionLocalizations
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (point : NativeActualTPointwiseSplit T j.opensRange) :
    NativeOriginalChartSectionLocalizations j T := by
  let κ : ∀ _ : Unit, Spec A ⟶ X := fun _ => j
  letI : ∀ i : Unit, IsOpenImmersion (κ i) := fun _ => inferInstanceAs (IsOpenImmersion j)
  let b (a : A) : Σ _ : Unit, A := ⟨(),a⟩
  refine ⟨fun a => nativeActualAtlasBasicPowers (A:=fun _ : Unit => A) κ (b a), ?_, ?_⟩
  · intro a
    exact nativeActualAtlasBasic_ringLocalizes (A:=fun _ : Unit => A) κ (b a)
  · intro a
    exact nativeActualAtlasBasic_modLocalizes_of_pointwise (A:=fun _ : Unit => A) κ (fun _ => point) (b a)

theorem nativeActualMeetEndRead_surjective_of_pointwiseSpec
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (point : NativeActualTPointwiseSplit T j.opensRange) :
    Function.Surjective (fun f : nativeActualMeetCoefficientSheaf j.opensRange T ⟶
      nativeActualMeetCoefficientSheaf j.opensRange T =>
        nativeActualMeetInsideEndRead j.opensRange j.opensRange le_rfl T f) := by
  intro f
  let L := nativeActualPointwiseChartSectionLocalizations j T point
  let P := (L.basicEndFamily f).asAtlasLocalEnd
  exact ⟨P.meetEnd, (P.meetEnd_inside_read j.opensRange le_rfl).trans
    (L.asAtlasLocalEnd_reads_actualTop f)⟩

#print axioms nativeActualPointwiseChartSectionLocalizations
#print axioms nativeActualMeetEndRead_surjective_of_pointwiseSpec
end HigherReconstruction.D5ActualAffine
end
