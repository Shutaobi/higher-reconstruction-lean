import D5ActualMeetTopEndRingEquiv
import D5ActualMeetEndSameTopScalar

/-! The actual top-meet conjugation respects the original Cartan
scalars on both copies of the same ordinary sheaf End. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B]

theorem nativeActualMeetTopEndRingEquiv_topScalar (T : X.Modules)
    (a : chartRing (⊤ : X.Opens)) :
    nativeActualMeetTopEndRingEquiv T (nativeActualGlobalEnd_scalar T a) =
      nativeActualGlobalEnd_scalar (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T) a := by
  let f : End T := nativeActualGlobalEnd_scalar T a
  apply nativeActualMeetEnd_eq_of_insideReads (⊤ : X.Opens) T
  intro V h
  calc
    _ = evalLinear V T f := nativeActualMeetTopEndRingEquiv_insideRead T V f
    _ = nativeActualMeetEndOnOpenScalar V T (nativeActualOpenRingRestriction ⊤ V le_top a) := by
      apply LinearMap.ext
      intro x
      exact nativeActualGlobalEnd_scalar_reads T a V x
    _ = _ := (nativeActualMeetInsideEndRead_topScalar (⊤ : X.Opens) V h T a).symm

def nativeActualMeetTopEndAlgEquiv (a : B →+* chartRing (⊤ : X.Opens)) (T : X.Modules) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Algebra B (End (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T)) :=
      nativeActualGlobalEndBaseAlgebra a (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T)
    End T ≃ₐ[B] End (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Algebra B (End (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T)) :=
    nativeActualGlobalEndBaseAlgebra a (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T)
  exact
    { toRingEquiv := nativeActualMeetTopEndRingEquiv T
      commutes' b := nativeActualMeetTopEndRingEquiv_topScalar T (a b) }

#print axioms nativeActualMeetTopEndRingEquiv_topScalar
#print axioms nativeActualMeetTopEndAlgEquiv
end HigherReconstruction.D5ActualAffine
end
