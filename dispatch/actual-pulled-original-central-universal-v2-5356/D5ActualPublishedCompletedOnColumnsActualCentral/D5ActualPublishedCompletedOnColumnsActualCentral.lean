import D5ActualPublishedCentralReducedMarkedColumn
import HigherReconstruction.D5GeoCechLabelledRestriction

/-! The native augmented completed Čech diagram yields the literal
OnColumns comparison with the global sections of the *same* five
canonical reduced summands.  No McKay representative is inserted
at this step. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}
variable (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')

theorem nativeD5PublishedCompleted_onColumns_actualCentralSections
    (v : Option Moment.V → End T) (idem : ∀ a, v a * v a = v a)
    (j' : nativeStructureModule (publishedCompletedCentralSurface K c i hi) ⟶ T')
    (p' : T' ⟶ nativeStructureModule (publishedCompletedCentralSurface K c i hi))
    (split' : j' ≫ p' = 𝟙 _)
    (readFree :
      let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
      let β := nativeD5PublishedCentralGamma K c i hi
      letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
      letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
      cut.red (v none) = End.of (p' ≫ j'))
    (oldAug :
      let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
      let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
      let E := NativeActualCechEndSlot U T
      letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
      letI : ∀ s, Algebra (Local.BaseRing c) (E s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T
      let e := ((nativeD5PublishedCompletedCechFaces K c i hi T hT).nonemptyRestrictions α).asStrict.edges
      Augmented (nativeActualCechOriginalAugmentation T U α).toLinearMap (delta e 0)
        (fun n => delta e (n+1)))
    (regular :
      let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
      let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
      let E := NativeActualCechEndSlot U T
      letI : ∀ s, Module (Local.BaseRing c) (E s) := fun s =>
        (nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T).toModule
      Time.Regular (timeMap c).t (Slots E 1) ∧ Time.Regular (timeMap c).t (Slots E 2)) :
    let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
    let β := nativeD5PublishedCentralGamma K c i hi
    let E := NativeActualCechEndSlot U T
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
    letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
    letI : ∀ s, Algebra (Local.BaseRing c) (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T
    let edges := ((nativeD5PublishedCompletedCechFaces K c i hi T hT).nonemptyRestrictions α).asStrict.edges
    let Aug := nativeActualCechOriginalAugmentation T U α
    let P := fun a : Moment.V => nativeD5PublishedCentralReducedMarkedSummand K c i hi cut (v (some a)) (idem (some a))
    let A : Moment.V → Type u := fun a => NativeActualGlobalSections (P a).summand
    letI : ∀ a, Module (centralRing K) (A a) := fun a =>
      nativeActualGlobalSectionBaseModule β (P a).summand
    OnColumns (c := c) (delta edges 0) (fun a => Aug (v a)) A := by
  let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let β := nativeD5PublishedCentralGamma K c i hi
  let E := NativeActualCechEndSlot U T
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
  letI : ∀ s, Algebra (Local.BaseRing c) (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T
  let edges := ((nativeD5PublishedCompletedCechFaces K c i hi T hT).nonemptyRestrictions α).asStrict.edges
  let Aug := nativeActualCechOriginalAugmentation T U α
  let P := fun a : Moment.V => nativeD5PublishedCentralReducedMarkedSummand K c i hi cut (v (some a)) (idem (some a))
  let A : Moment.V → Type u := fun a => NativeActualGlobalSections (P a).summand
  letI : ∀ a, Module (centralRing K) (A a) := fun a =>
    nativeActualGlobalSectionBaseModule β (P a).summand
  have h : Augmented Aug.toLinearMap (delta edges 0) (fun n => delta edges (n+1)) := oldAug
  change OnColumns (c := c) (delta edges 0) (fun a => Aug (v a)) A
  apply onColumns_of_reduction cut Aug (delta edges 0) (delta edges 1) v idem A
    h.inject h.zero h.one regular.1 regular.2
  intro a
  exact ⟨nativeD5PublishedCentralReducedMarkedColumnEquiv K c i hi cut (v (some a)) (v none)
    (idem (some a)) j' p' split' readFree⟩

#print axioms nativeD5PublishedCompleted_onColumns_actualCentralSections
end HigherReconstruction.D5ActualAffine
end
