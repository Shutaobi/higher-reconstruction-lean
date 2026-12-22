import D5ActualOriginalSameUEndTripleCocycle
import D5ActualSelfExtensionTriangularLinear
import D5ActualMeetInsideEndReadAlgebra

/-! On every actual open contained in the selected original triple,
the genuine End(T) cocycle gives the compatible unipotent
transition automorphisms of two copies of the same sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

private theorem nativeActualMeetInsideEndRead_add_forSelfExtension
    {X : Scheme.{u}} (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (f g : End (nativeActualMeetCoefficientSheaf W T)) :
    nativeActualMeetInsideEndRead W V h T (f + g) =
      nativeActualMeetInsideEndRead W V h T f + nativeActualMeetInsideEndRead W V h T g := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let a : R →+* chartRing (⊤ : X.Opens) := RingHom.id R
  letI : Algebra R (End (nativeActualMeetCoefficientSheaf W T)) :=
    nativeActualGlobalEndBaseAlgebra a (nativeActualMeetCoefficientSheaf W T)
  letI : Algebra R (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra a V T
  exact (nativeActualMeetInsideEndReadAlg a W V h T).map_add f g

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndCechTripleTransition
    (g : NativeD5OriginalEndCechOrderedSlots K T 1) (t : StacksIncreasingIndex 6 2)
    (V : (literalSixChartScheme K).Opens) (h : V ≤ nativeD5OriginalCechTupleOpen K t)
    (j : Fin 3) :
    (chartSections V T × chartSections V T) ≃ₗ[chartRing V] (chartSections V T × chartSections V T) :=
  nativeActualSelfExtensionTransition
    (nativeActualMeetInsideEndRead (nativeD5OriginalCechTupleOpen K t) V h T
      (nativeD5OriginalEndCechTripleEnd K T g t j))

theorem nativeD5OriginalEndCechTripleTransition_cocycle
    (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)
    (hc : nativeD5OriginalEndSheafTopDifferential K T 1 c = 0)
    (t : StacksIncreasingIndex 6 2) (V : (literalSixChartScheme K).Opens)
    (h : V ≤ nativeD5OriginalCechTupleOpen K t) :
    let g := nativeD5OriginalEndCechOrderedAddEquiv K T 1 c
    (nativeD5OriginalEndCechTripleTransition K T g t V h 2).trans
      (nativeD5OriginalEndCechTripleTransition K T g t V h 0) =
        nativeD5OriginalEndCechTripleTransition K T g t V h 1 := by
  dsimp only
  unfold nativeD5OriginalEndCechTripleTransition
  rw [nativeActualSelfExtensionTransition_trans]
  apply congrArg (fun e : NativeActualEndOnOpen T V => nativeActualSelfExtensionTransition e)
  rw [← nativeActualMeetInsideEndRead_add_forSelfExtension,
    nativeD5OriginalEndCechTriple_cocycle_fromDeltaOne K T c hc t]

#print axioms nativeD5OriginalEndCechTripleTransition
#print axioms nativeD5OriginalEndCechTripleTransition_cocycle
end HigherReconstruction.D5ActualAffine
end
