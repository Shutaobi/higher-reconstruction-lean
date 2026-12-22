import D5ActualOriginalSameUEndPairTransition
import D5ActualOriginalCechMeetEndFaceRead

/-! Genuine section restriction commutes with the triangular
transition, on any two nested opens inside the original pair.
The second component is the same restriction of the same T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

theorem nativeActualMeetSelfExtensionTransition_natural
    {X : Scheme.{u}} (W U V : X.Opens) (hU : U ≤ W) (h : V ≤ U) (T : X.Modules)
    (f : End (nativeActualMeetCoefficientSheaf W T)) (p : chartSections U T × chartSections U T) :
    letI : Module (chartRing U) (chartSections V T) := nativeActualSectionModule U V h T
    let r := nativeActualSectionsRestriction U V h T
    let a := nativeActualSelfExtensionTransition (nativeActualMeetInsideEndRead W U hU T f)
    let b := nativeActualSelfExtensionTransition (nativeActualMeetInsideEndRead W V (h.trans hU) T f)
    (r (a p).1, r (a p).2) = b (r p.1, r p.2) := by
  letI : Module (chartRing U) (chartSections V T) := nativeActualSectionModule U V h T
  let r := nativeActualSectionsRestriction U V h T
  let fU := nativeActualMeetInsideEndRead W U hU T f
  let fV := nativeActualMeetInsideEndRead W V (h.trans hU) T f
  change (r (p.1 + fU p.2), r p.2) = (r p.1 + fV (r p.2), r p.2)
  apply Prod.ext _ rfl
  rw [map_add]
  exact congrArg (fun x : chartSections V T => r p.1 + x)
    (nativeActualMeetInsideEndRead_natural W U V hU h T f p.2).symm

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechPairTransition_natural
    (g : NativeD5OriginalEndCechOrderedSlots K T 1) (t : StacksIncreasingIndex 6 1)
    (U V : (literalSixChartScheme K).Opens) (hU : U ≤ nativeD5OriginalCechTupleOpen K t)
    (h : V ≤ U) (p : chartSections U T × chartSections U T) :
    letI : Module (chartRing U) (chartSections V T) := nativeActualSectionModule U V h T
    let r := nativeActualSectionsRestriction U V h T
    let a := nativeD5OriginalEndCechPairTransition K T g t U hU
    let b := nativeD5OriginalEndCechPairTransition K T g t V (h.trans hU)
    (r (a p).1, r (a p).2) = b (r p.1, r p.2) :=
  nativeActualMeetSelfExtensionTransition_natural _ _ _ hU h T
    (nativeD5OriginalEndCechPairEnd K T g t) p

#print axioms nativeActualMeetSelfExtensionTransition_natural
#print axioms nativeD5OriginalEndCechPairTransition_natural
end HigherReconstruction.D5ActualAffine
end
