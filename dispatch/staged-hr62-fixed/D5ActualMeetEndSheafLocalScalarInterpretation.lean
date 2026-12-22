import D5ActualMeetEndSheafLocalInterpretation
import D5ActualMeetEndOpenModule
import D5ActualMeetInsideEndReadRingHom

/-! The internal local End interpretation has the actual O(W)
module action: at V ≤ W it multiplies by the restricted section.
No claim that End of sections suffices on an arbitrary V. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetEndModuleSheafLocalEquiv_scalar_read (T : X.Modules)
    (W V : X.Opens) (h : V ≤ W) (a : chartRing W)
    (f : End (nativeActualMeetCoefficientSheaf W T)) (x : chartSections V T) :
    (nativeActualMeetEndModuleSheafLocalEquiv T W
      (@SMul.smul (X.presheaf.obj (op W)) (End (nativeActualMeetCoefficientSheaf W T))
        (nativeActualMeetEndOpenModule W T).toSMul a f)).on V h x =
    (nativeActualOpenRingRestriction W V h a) • (nativeActualMeetEndModuleSheafLocalEquiv T W f).on V h x := by
  let g := nativeActualMeetInsideEndReadRingHom W V h T
  let s := nativeActualMeetEndOpenScalar W T a
  let r : chartRing V := nativeActualOpenRingRestriction W V h a
  change g (s * f) x = r • g f x
  calc
    _ = (g s * g f) x :=
      congrArg (fun q : NativeActualEndOnOpen T V => q x) (g.map_mul s f)
    _ = (nativeActualMeetEndOnOpenScalar V T r * g f) x :=
      congrArg (fun q : NativeActualEndOnOpen T V => (q * g f) x)
        (nativeActualMeetEndOpenScalar_insideRead W V h T a)
    _ = _ := rfl

#print axioms nativeActualMeetEndModuleSheafLocalEquiv_scalar_read
end HigherReconstruction.D5ActualAffine
end
