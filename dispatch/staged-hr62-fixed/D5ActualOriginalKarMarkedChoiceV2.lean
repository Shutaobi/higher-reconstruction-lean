import D5ActualWholeCentralOriginalMarkedCBH
import D5ActualExtendedMarkedOppositeUniversal

/-! Exact named-input adapter for Karmazyn Thm. 3.3 and Prop. 4.15
on the actual independently glued old D5 model, once its originally
chosen basic bundle is supplied. The source presentation is in End^op;
the adapter retains the original vertices and reverses all paired
arrows. The complex source theorem is not reasserted over arbitrary K. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open Moment.Transfer Moment.Transfer.Extending Moment.Transfer.GeometryMap.Reduction
universe u
variable {K : Type u} [Field K] [CharZero K]

structure NativeActualOriginalKarMarkedChoice (U : (independentOldRawScheme K).Modules) where
  unit : nativeStructureModule (independentOldRawScheme K) ⟶ U
  projection : U ⟶ nativeStructureModule (independentOldRawScheme K)
  isSplit : unit ≫ projection = 𝟙 (nativeStructureModule (independentOldRawScheme K))
  namedOpposite :
    letI := nativeActualOldCartanEndAlgebra U
    Extended (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (End U)ᵐᵒᵖ
  namedUniversal :
    letI := nativeActualOldCartanEndAlgebra U
    Universal namedOpposite
  namedFree :
    letI := nativeActualOldCartanEndAlgebra U
    MulOpposite.unop (namedOpposite.E none) = projection ≫ unit

namespace NativeActualOriginalKarMarkedChoice
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

def actualOrdinaryDiagram : NativeActualOriginalMarkedCBH U := by
  letI := nativeActualOldCartanEndAlgebra U
  exact D.namedOpposite.ofMarkedOpposite

theorem actualOrdinaryDiagram_universal :
    letI := nativeActualOldCartanEndAlgebra U
    Universal D.actualOrdinaryDiagram := by
  letI := nativeActualOldCartanEndAlgebra U
  let E : Extended (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (End U)ᵐᵒᵖ :=
    D.namedOpposite
  have hE : Universal E := D.namedUniversal
  change Universal E.ofMarkedOpposite
  exact Extending.Extended.ofMarkedOpposite_universal (R := OriginalParameters K)
    (B := End U) E hE

theorem actualOrdinaryDiagram_reads_free :
    letI := nativeActualOldCartanEndAlgebra U
    D.actualOrdinaryDiagram.E none = D.projection ≫ D.unit := by
  letI := nativeActualOldCartanEndAlgebra U
  exact D.namedFree

variable {c i : K} {hi : i ^ 2 = -1}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))
variable (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))

def actualCentralTimeDiagram : NativeActualCentralMarkedCBHZero Vt :=
  P.actualCentralTimeMarkedCBH ft D.actualOrdinaryDiagram

theorem actualCentralTimeDiagram_reads_free :
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
    (D.actualCentralTimeDiagram P ft).E none = P.actualCentralTimeMark ft D.unit D.projection := by
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
  exact P.actualCentralTimeMarkedCBH_reads_free ft D.actualOrdinaryDiagram D.unit D.projection
    D.actualOrdinaryDiagram_reads_free

#print axioms actualOrdinaryDiagram_universal
#print axioms actualOrdinaryDiagram_reads_free
#print axioms actualCentralTimeDiagram_reads_free
end NativeActualOriginalKarMarkedChoice
end HigherReconstruction.D5ActualAffine
end
