import D5ActualWholeCentralOldZeroComparison
import D5ActualRelativeSectionUnitAlongComposite

/-! The same originally chosen bundle restricts along the two actual
paths to the whole central surface. In the origin path the equality
on the base map is the checked original Cartesian comparison, not a
new choice of an isomorphic underlying bundle. The local tensor-unit
certificates are distinct from these identities of scheme arrows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u
private theorem relativeUnit_transport_back
    {X Y : Scheme.{u}} {M : X.Modules} {N : Y.Modules} {f g : Y ⟶ X} (e : f = g)
    (η : NativeActualRelativeSectionUnit f M N) :
    ((e.symm ▸ (e ▸ η : NativeActualRelativeSectionUnit g M N)) :
      NativeActualRelativeSectionUnit f M N) = η := by
  cases e
  rfl

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {T₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}

def nativeD5WholeCentralUnitViaOriginalZero
    (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U T₀)
    (η' : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) T₀ T') :
    NativeActualRelativeSectionUnit (publishedWholeCentralToOld K c i hi) U T' :=
  publishedWholeCentralToOldZero_reads_old K c i hi ▸ η₀.alongComposite η'

theorem nativeD5WholeCentralUnitViaOriginalZero_in_original_coordinates
    (η₀ : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) U T₀)
    (η' : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) T₀ T') :
    (((publishedWholeCentralToOldZero_reads_old K c i hi).symm ▸
        (nativeD5WholeCentralUnitViaOriginalZero K c i hi η₀ η')) :
        NativeActualRelativeSectionUnit
          (publishedWholeCentralToOldZero K c i hi ≫ independentOldZeroCartanToOld K) U T') =
      η₀.alongComposite η' :=
  relativeUnit_transport_back (publishedWholeCentralToOldZero_reads_old K c i hi) (η₀.alongComposite η')

def nativeD5WholeCentralUnitViaLiteralTime
    (η : NativeActualRelativeSectionUnit
      (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) U T)
    (η' : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T') :
    NativeActualRelativeSectionUnit (publishedWholeCentralToOld K c i hi) U T' :=
  η.alongComposite η'

theorem nativeD5WholeCentralUnitViaLiteralTime_reads
    (η : NativeActualRelativeSectionUnit
      (publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi) U T)
    (η' : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T T')
    (W : (independentOldRawScheme K).Opens) (x : chartSections W U) :
    (nativeD5WholeCentralUnitViaLiteralTime K c i hi η η').nat.app (op W) x =
      η'.nat.app (op ((publishedIndependentCompletedToArc K c i hi ≫
        publishedIndependentArcToOld K c i hi) ⁻¹ᵁ W)) (η.nat.app (op W) x) :=
  η.alongComposite_reads η' W x

#print axioms nativeD5WholeCentralUnitViaOriginalZero
#print axioms nativeD5WholeCentralUnitViaOriginalZero_in_original_coordinates
#print axioms nativeD5WholeCentralUnitViaLiteralTime
#print axioms nativeD5WholeCentralUnitViaLiteralTime_reads
end HigherReconstruction.D5ActualAffine
end
