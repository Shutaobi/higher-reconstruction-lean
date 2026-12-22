import D5ActualMeetCoefficientModuleMap
import D5ActualMeetEndGenuineRestrictFace
import D5ActualMeetEndInsideSeparated

/-! Every genuine meet restriction keeps a fixed global endomorphism
of the same bundle. This uses its actual section naturality, not an
identification of unrelated local endomorphism rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualMeetInsideEndRead_globalMap (W V : X.Opens) (h : V ≤ W) (f : End T) :
    nativeActualMeetInsideEndRead W V h T (nativeActualMeetCoefficientModuleMap W f) =
      evalLinear V T f := by
  apply LinearMap.ext
  intro x
  apply (nativeActualMeetSectionsInsideEquiv W V h T).injective
  simp only [nativeActualMeetSectionsInsideEquiv_apply]
  rw [nativeActualMeetInsideEndRead_eval]
  let r : op V ⟶ op (V ⊓ W) := (homOfLE (inf_le_left : V ⊓ W ≤ V)).op
  change f.val.app (op (V ⊓ W)) (T.val.map r x) = T.val.map r (f.val.app (op V) x)
  exact PresheafOfModules.naturality_apply f.val r x

theorem nativeActualMeetEndRestrict_globalMap (W V : X.Opens) (h : V ≤ W) (f : End T) :
    nativeActualMeetEndRestrict W V h T (nativeActualMeetCoefficientModuleMap W f) =
      nativeActualMeetCoefficientModuleMap V f := by
  apply nativeActualMeetEnd_eq_of_insideReads V T
  intro Z hz
  calc
    _ = nativeActualMeetInsideEndRead W Z (hz.trans h) T (nativeActualMeetCoefficientModuleMap W f) :=
      nativeActualMeetEndRestrict_insideRead W V Z h hz T (nativeActualMeetCoefficientModuleMap W f)
    _ = evalLinear Z T f := nativeActualMeetInsideEndRead_globalMap W Z (hz.trans h) f
    _ = _ := (nativeActualMeetInsideEndRead_globalMap V Z hz f).symm

#print axioms nativeActualMeetInsideEndRead_globalMap
#print axioms nativeActualMeetEndRestrict_globalMap
end HigherReconstruction.D5ActualAffine
end
