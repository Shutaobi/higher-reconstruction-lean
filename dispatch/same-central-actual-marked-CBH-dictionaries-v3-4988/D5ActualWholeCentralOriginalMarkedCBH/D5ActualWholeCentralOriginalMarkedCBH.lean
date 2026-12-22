import D5ActualWholeCentralOldEndMomentZero
import D5ActualExtendedSpecializeVanishingMoments

/-! Specialize the specified original marked CBH diagram on the
same actual U along each genuine whole-central path. Both resulting
diagrams read the same original arrows and vertices; their scalars
are the true central contraction scalars. Hypotheses supply the
named original realization, not a new unmarked central algebra. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open Moment.Transfer Moment.Transfer.Extending Moment.Transfer.GeometryMap.Reduction
universe u
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}

def nativeActualOldCartanEndAlgebra (U : (independentOldRawScheme K).Modules) :
    Algebra (OriginalParameters K) (End U) :=
  nativeActualGlobalEndBaseAlgebra
    ((nativeActualContractionGammaHom (independentOldRawWireProjection K)).comp (originalBToSurface K)) U

abbrev NativeActualOriginalMarkedCBH (U : (independentOldRawScheme K).Modules) :=
  letI := nativeActualOldCartanEndAlgebra U
  Extended (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (End U)

abbrev NativeActualCentralMarkedCBHZero (V : (publishedCompletedCentralSurface K c i hi).Modules) :=
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V
  Extended (0 : Weyl.Vec (centralRing K)) (End V)

namespace NativeD5WholeCentralSameOriginalUnits
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))
variable (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))

def actualCentralOrigZeroMarkedCBH (D : NativeActualOriginalMarkedCBH U) :
    NativeActualCentralMarkedCBHZero V₀ := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  exact D.specializeVanishingMoments (P.actualCentralOrigZeroEndHom f₀)
    (P.actualCentralOrigZeroEndHom_originalMoment_zero f₀)

def actualCentralTimeMarkedCBH (D : NativeActualOriginalMarkedCBH U) :
    NativeActualCentralMarkedCBHZero Vt := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
  exact D.specializeVanishingMoments (P.actualCentralTimeEndHom ft)
    (P.actualCentralTimeEndHom_originalMoment_zero ft)

theorem actualCentralEndAlgEquiv_reads_markedCBH (D : NativeActualOriginalMarkedCBH U) :
    letI := nativeActualOldCartanEndAlgebra U
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
    (∀ j, P.actualCentralEndAlgEquiv f₀ ft ((P.actualCentralOrigZeroMarkedCBH f₀ D).E j) =
      (P.actualCentralTimeMarkedCBH ft D).E j) ∧
    (∀ a, P.actualCentralEndAlgEquiv f₀ ft ((P.actualCentralOrigZeroMarkedCBH f₀ D).X a) =
      (P.actualCentralTimeMarkedCBH ft D).X a) ∧
    P.actualCentralEndAlgEquiv f₀ ft (P.actualCentralOrigZeroMarkedCBH f₀ D).U =
      (P.actualCentralTimeMarkedCBH ft D).U ∧
    P.actualCentralEndAlgEquiv f₀ ft (P.actualCentralOrigZeroMarkedCBH f₀ D).Z =
      (P.actualCentralTimeMarkedCBH ft D).Z := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
  exact ⟨fun j => P.actualCentralEndAlgEquiv_reads_all_oldEnd f₀ ft (D.E j),
    fun a => P.actualCentralEndAlgEquiv_reads_all_oldEnd f₀ ft (D.X a),
    P.actualCentralEndAlgEquiv_reads_all_oldEnd f₀ ft D.U,
    P.actualCentralEndAlgEquiv_reads_all_oldEnd f₀ ft D.Z⟩

theorem actualCentralTimeMarkedCBH_reads_free (D : NativeActualOriginalMarkedCBH U)
    (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) :
    letI := nativeActualOldCartanEndAlgebra U
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
    D.E none = p ≫ j → (P.actualCentralTimeMarkedCBH ft D).E none = P.actualCentralTimeMark ft j p := by
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
  intro mark
  change P.actualCentralTimeEndHom ft (D.E none) = _
  rw [mark, P.actualCentralTimeEndHom_reads_original_free ft j p]

#print axioms actualCentralOrigZeroMarkedCBH
#print axioms actualCentralTimeMarkedCBH
#print axioms actualCentralEndAlgEquiv_reads_markedCBH
#print axioms actualCentralTimeMarkedCBH_reads_free
end NativeD5WholeCentralSameOriginalUnits
end HigherReconstruction.D5ActualAffine
end
