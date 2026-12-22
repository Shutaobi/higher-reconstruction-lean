import D5ActualMeetEndModuleSheaf
import D5ActualMeetEndLocalFamily
import D5ActualMeetEndInsideSeparated

/-! The genuine coefficient is the local End of the original T:
on W its end has exactly the natural linear actions on all opens
below W, with the original restriction, not just the top read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private theorem nativeActualAtlasLocalEnd_ext_on {W : X.Opens} {T : X.Modules}
    {P Q : AtlasLocalEnd T W} (h : ∀ (V : X.Opens) (hv : V ≤ W), P.on V hv = Q.on V hv) :
    P = Q := by
  cases P with
  | mk f fn =>
    cases Q with
    | mk g gn =>
      have same : f = g := funext fun V => funext fun hv => h V hv
      subst g
      rfl

def nativeActualMeetEndLocalEquiv (W : X.Opens) (T : X.Modules) :
    End (nativeActualMeetCoefficientSheaf W T) ≃ AtlasLocalEnd T W where
  toFun := nativeActualMeetEndToAtlasLocal W T
  invFun P := P.meetEnd
  left_inv f := by
    apply nativeActualMeetEnd_eq_of_insideReads W T
    intro V hv
    exact (nativeActualMeetEndToAtlasLocal W T f).meetEnd_inside_read V hv
  right_inv P := by
    apply nativeActualAtlasLocalEnd_ext_on
    intro V hv
    exact P.meetEnd_inside_read V hv

def nativeActualMeetEndModuleSheafLocalEquiv (T : X.Modules) (W : X.Opens) :
    chartSections W (nativeActualMeetEndModuleSheaf T) ≃ AtlasLocalEnd T W :=
  nativeActualMeetEndLocalEquiv W T

theorem nativeActualMeetEndModuleSheafLocalEquiv_restrict (T : X.Modules) {W V : X.Opens}
    (h : V ≤ W) (f : chartSections W (nativeActualMeetEndModuleSheaf T))
    (Z : X.Opens) (hz : Z ≤ V) :
    (nativeActualMeetEndModuleSheafLocalEquiv T V
      ((nativeActualMeetEndModuleSheaf T).val.presheaf.map (homOfLE h).op f)).on Z hz =
    (nativeActualMeetEndModuleSheafLocalEquiv T W f).on Z (hz.trans h) :=
  nativeActualMeetEndRestrict_insideRead W V Z h hz T f

#print axioms nativeActualMeetEndLocalEquiv
#print axioms nativeActualMeetEndModuleSheafLocalEquiv
#print axioms nativeActualMeetEndModuleSheafLocalEquiv_restrict
end HigherReconstruction.D5ActualAffine
end
