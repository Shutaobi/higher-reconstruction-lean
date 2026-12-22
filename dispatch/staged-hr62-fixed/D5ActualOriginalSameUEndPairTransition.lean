import D5ActualOriginalSameUEndTripleTransition
import D5ActualMeetEndGenuineRestrictFace

/-! Read the actual pair transition from the original degree-one
component. Its genuine restriction to an inside-open of the
triple is the very triple transition used in the cocycle law. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndCechPairEnd
    (g : NativeD5OriginalEndCechOrderedSlots K T 1) (t : StacksIncreasingIndex 6 1) :
    End (nativeActualMeetCoefficientSheaf (nativeD5OriginalCechTupleOpen K t) T) :=
  g t

theorem nativeD5OriginalEndCechTripleEnd_reads_pair
    (g : NativeD5OriginalEndCechOrderedSlots K T 1) (t : StacksIncreasingIndex 6 2) (j : Fin 3) :
    let p := (Fin.succAboveOrderEmb j).trans t
    let f := nativeD5OriginalCechTupleDrop K t j
    nativeD5OriginalEndCechTripleEnd K T g t j =
      nativeActualMeetEndRestrict (nativeD5OriginalCechTupleOpen K p)
        (nativeD5OriginalCechTupleOpen K t) (leOfHom f) T (nativeD5OriginalEndCechPairEnd K T g p) := by
  let p := (Fin.succAboveOrderEmb j).trans t
  let q := nativeD5OriginalCechTupleDrop K t j
  let h : nativeD5OriginalCechTupleOpen K t ≤ nativeD5OriginalCechTupleOpen K p := leOfHom q
  let a := nativeD5OriginalEndCechPairEnd K T g p
  have hq : homOfLE h = q := Subsingleton.elim _ _
  change ((nativeActualMeetEndModuleSheaf T).val.presheaf.map q.op a :
      End (nativeActualMeetCoefficientSheaf (nativeD5OriginalCechTupleOpen K t) T)) =
    nativeActualMeetEndRestrict (nativeD5OriginalCechTupleOpen K p)
      (nativeD5OriginalCechTupleOpen K t) h T a
  rw [← hq]
  exact nativeActualMeetEndModuleSheaf_restrict T h a

def nativeD5OriginalEndCechPairTransition
    (g : NativeD5OriginalEndCechOrderedSlots K T 1) (t : StacksIncreasingIndex 6 1)
    (V : (literalSixChartScheme K).Opens) (h : V ≤ nativeD5OriginalCechTupleOpen K t) :
    (chartSections V T × chartSections V T) ≃ₗ[chartRing V] (chartSections V T × chartSections V T) :=
  nativeActualSelfExtensionTransition (nativeActualMeetInsideEndRead
    (nativeD5OriginalCechTupleOpen K t) V h T (nativeD5OriginalEndCechPairEnd K T g t))

theorem nativeD5OriginalEndCechTripleTransition_reads_pair
    (g : NativeD5OriginalEndCechOrderedSlots K T 1) (t : StacksIncreasingIndex 6 2)
    (V : (literalSixChartScheme K).Opens) (h : V ≤ nativeD5OriginalCechTupleOpen K t)
    (j : Fin 3) :
    nativeD5OriginalEndCechTripleTransition K T g t V h j =
      nativeD5OriginalEndCechPairTransition K T g ((Fin.succAboveOrderEmb j).trans t) V
        (h.trans (leOfHom (nativeD5OriginalCechTupleDrop K t j))) := by
  unfold nativeD5OriginalEndCechTripleTransition nativeD5OriginalEndCechPairTransition
  apply congrArg (fun e : NativeActualEndOnOpen T V => nativeActualSelfExtensionTransition e)
  rw [nativeD5OriginalEndCechTripleEnd_reads_pair]
  exact nativeActualMeetEndRestrict_insideRead _ _ _ _ _ _ _

#print axioms nativeD5OriginalEndCechTripleEnd_reads_pair
#print axioms nativeD5OriginalEndCechTripleTransition_reads_pair
end HigherReconstruction.D5ActualAffine
end
