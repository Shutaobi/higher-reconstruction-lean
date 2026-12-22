import D5ActualMeetEndSandwichLinear
import D5ActualMeetEndGlobalMapRestrict
import D5ActualMeetEndGenuineRestrictMul

/-! The literal sandwich commutes with the genuine restrictions of
the original End module sheaf. Both global operands are unchanged. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualMeetEndSandwichLinear_restrict (a b : End T) {W V : X.Opens} (h : V ≤ W)
    (f : chartSections W (nativeActualMeetEndModuleSheaf T)) :
    (nativeActualMeetEndModuleSheaf T).val.presheaf.map (homOfLE h).op
        (nativeActualMeetEndSandwichLinear W a b f) =
      nativeActualMeetEndSandwichLinear V a b
        ((nativeActualMeetEndModuleSheaf T).val.presheaf.map (homOfLE h).op f) := by
  change nativeActualMeetEndRestrict W V h T
      (nativeActualMeetCoefficientModuleMap W a * f * nativeActualMeetCoefficientModuleMap W b) =
    nativeActualMeetCoefficientModuleMap V a * nativeActualMeetEndRestrict W V h T f *
      nativeActualMeetCoefficientModuleMap V b
  rw [nativeActualMeetEndRestrict_mul, nativeActualMeetEndRestrict_mul,
    nativeActualMeetEndRestrict_globalMap, nativeActualMeetEndRestrict_globalMap]

#print axioms nativeActualMeetEndSandwichLinear_restrict
end HigherReconstruction.D5ActualAffine
end
