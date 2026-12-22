import D5ActualMeetEndInsideSeparated
import D5ActualAtlasChartPrincipalEndGlueNatural

/-! Top section evaluation on one actual affine chart is injective on
the genuine End of its meet coefficient. This direction uses only
localization uniqueness and the native principal basis, not a lift. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open NativeOriginalChartBasicEndFamily
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {j : Spec A ⟶ X}
    [IsOpenImmersion j] {T : X.Modules}

theorem nativeActualMeetEndRead_injective_of_chartLocalizations
    (L : NativeOriginalChartSectionLocalizations j T) :
    Function.Injective (fun f : nativeActualMeetCoefficientSheaf j.opensRange T ⟶
      nativeActualMeetCoefficientSheaf j.opensRange T =>
        nativeActualMeetInsideEndRead j.opensRange j.opensRange le_rfl T f) := by
  intro f g top
  let W := j.opensRange
  let F := nativeActualMeetInsideEndRead W W le_rfl T f
  have basic (a : A) :
      nativeActualMeetInsideEndRead W (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen_le j a) T f =
      nativeActualMeetInsideEndRead W (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen_le j a) T g := by
    let Z := nativeActualChartBasicOpen j a
    let l := nativeActualChartBasicOpen_le j a
    let r := nativeActualSectionsRestriction W Z l T
    obtain ⟨_, _, unique⟩ := L.principalExtension F a
    have gread (x : chartSections W T) :
        nativeActualMeetInsideEndRead W Z l T g (r x) = r (F x) :=
      (nativeActualMeetInsideEndRead_natural W W Z le_rfl l T g x).trans
        (congrArg (fun z : chartSections W T => r z) (LinearMap.congr_fun top x).symm)
    exact (unique _ (nativeActualMeetInsideEndRead_natural W W Z le_rfl l T f)).trans
      ((unique _ gread).symm)
  apply nativeActualMeetEnd_eq_of_insideReads W T
  intro V hV
  apply LinearMap.ext
  intro x
  apply nativeActualSection_eq_of_chartBasicReads j V hV T
  intro i
  let Z := nativeActualChartBasicOpen j i.val
  let r := nativeActualSectionsRestriction V Z i.property T
  change r (nativeActualMeetInsideEndRead W V hV T f x) =
    r (nativeActualMeetInsideEndRead W V hV T g x)
  calc
    _ = nativeActualMeetInsideEndRead W Z (i.property.trans hV) T f (r x) :=
      (nativeActualMeetInsideEndRead_natural W V Z hV i.property T f x).symm
    _ = nativeActualMeetInsideEndRead W Z (i.property.trans hV) T g (r x) :=
      congrArg (fun b : NativeActualEndOnOpen T Z => b (r x)) (basic i.val)
    _ = _ := nativeActualMeetInsideEndRead_natural W V Z hV i.property T g x

#print axioms nativeActualMeetEndRead_injective_of_chartLocalizations
end HigherReconstruction.D5ActualAffine
end
