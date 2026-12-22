import D5ActualMeetEndOpenModule
import D5ActualGlobalEndAlgebraScalar

/-! The local O(W)-action on the actual End-module sheaf and the
older top-scalar action on End(C_W(T)) agree after restriction.
Both use the same original T and the actual structure sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetInsideEndRead_topScalar (W V : X.Opens) (h : V ≤ W)
    (T : X.Modules) (a : chartRing (⊤ : X.Opens)) :
    nativeActualMeetInsideEndRead W V h T
      (nativeActualGlobalEnd_scalar (nativeActualMeetCoefficientSheaf W T) a) =
    nativeActualMeetEndOnOpenScalar V T (nativeActualOpenRingRestriction ⊤ V le_top a) := by
  apply LinearMap.ext
  intro x
  let C := nativeActualMeetCoefficientSheaf W T
  let f := nativeActualGlobalEnd_scalar C a
  let e := nativeActualMeetSectionsInsideEquiv W V h T
  let r : chartRing V := nativeActualOpenRingRestriction ⊤ V le_top a
  apply e.injective
  calc
    _ = evalLinear V C f (e x) := nativeActualMeetInsideEndRead_eval W V h T f x
    _ = r • e x := nativeActualGlobalEnd_scalar_reads C a V (e x)
    _ = e (r • x) := (e.map_smul r x).symm
    _ = _ := rfl

theorem nativeActualMeetEndOpenScalar_topRestriction (W : X.Opens) (T : X.Modules)
    (a : chartRing (⊤ : X.Opens)) :
    nativeActualMeetEndOpenScalar W T (nativeActualOpenRingRestriction ⊤ W le_top a) =
      nativeActualGlobalEnd_scalar (nativeActualMeetCoefficientSheaf W T) a := by
  apply nativeActualMeetEnd_eq_of_insideReads W T
  intro V h
  let S := nativeActualMeetEndOnOpenScalar V T
  let r := nativeActualOpenRingRestriction (⊤ : X.Opens) W le_top a
  calc
    _ = S (nativeActualOpenRingRestriction W V h r) :=
      nativeActualMeetEndOpenScalar_insideRead W V h T r
    _ = S (nativeActualOpenRingRestriction ⊤ V le_top a) :=
      congrArg S (nativeActualOpenRingRestriction_comp_apply (⊤ : X.Opens) W V le_top h a).symm
    _ = _ := (nativeActualMeetInsideEndRead_topScalar W V h T a).symm

theorem nativeActualMeetEndOpenModule_baseSMul {B : Type u} [CommRing B]
    (a : B →+* chartRing (⊤ : X.Opens)) (W : X.Opens) (T : X.Modules)
    (b : B) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    @SMul.smul (X.presheaf.obj (op W)) (End (nativeActualMeetCoefficientSheaf W T))
      (nativeActualMeetEndOpenModule W T).toSMul (nativeActualOpenBaseScalar a W b) f =
    @SMul.smul B (End (nativeActualMeetCoefficientSheaf W T))
      (nativeActualGlobalEndBaseAlgebra a (nativeActualMeetCoefficientSheaf W T)).toSMul b f := by
  let C := nativeActualMeetCoefficientSheaf W T
  let scalar : End C := nativeActualGlobalEnd_scalar C (a b)
  change nativeActualMeetEndOpenScalar W T (nativeActualOpenBaseScalar a W b) * f = scalar * f
  exact congrArg (fun g : End C => g * f)
    (nativeActualMeetEndOpenScalar_topRestriction W T (a b))

#print axioms nativeActualMeetInsideEndRead_topScalar
#print axioms nativeActualMeetEndOpenScalar_topRestriction
#print axioms nativeActualMeetEndOpenModule_baseSMul
end HigherReconstruction.D5ActualAffine
end
