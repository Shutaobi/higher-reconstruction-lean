import D5ActualMeetEndModuleSheaf
import D5ActualPointwiseChartMeetEndLift
import D5ActualAffineMeetEndReadInjective

/-! On any genuine affine chart of the same X, not just the six
original supports, the actual End sheaf sections are determined
by and realize the section endomorphisms of the same T. This is a
first step towards the intrinsic O-linear localization check. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

def nativeActualMeetEndModuleSheafEvaluation (W : X.Opens) (T : X.Modules)
    (f : chartSections W (nativeActualMeetEndModuleSheaf T)) :
    NativeActualEndOnOpen T W :=
  nativeActualMeetInsideEndRead W W le_rfl T f

theorem nativeActualMeetEndModuleSheafEvaluation_bijective
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (point : NativeActualTPointwiseSplit T j.opensRange) :
    Function.Bijective (nativeActualMeetEndModuleSheafEvaluation j.opensRange T) := by
  change Function.Bijective
    (fun f : End (nativeActualMeetCoefficientSheaf j.opensRange T) =>
      nativeActualMeetInsideEndRead j.opensRange j.opensRange le_rfl T f)
  let L := nativeActualPointwiseChartSectionLocalizations j T point
  exact ⟨nativeActualMeetEndRead_injective_of_chartLocalizations L,
    nativeActualMeetEndRead_surjective_of_pointwiseSpec j T point⟩

#print axioms nativeActualMeetEndModuleSheafEvaluation
#print axioms nativeActualMeetEndModuleSheafEvaluation_bijective
end HigherReconstruction.D5ActualAffine
end
