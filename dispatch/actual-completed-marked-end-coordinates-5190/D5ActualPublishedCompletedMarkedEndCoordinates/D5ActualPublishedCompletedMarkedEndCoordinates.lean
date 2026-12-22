import D5ActualPublishedCompletedMarkedSectionSplit
import D5ActualContractionFreeCoordinateMark

/-! The original marked O-projector acts on the actual completed Γ(T)
coordinates as the free projection. No stable or derived quotient, or
assertion that pushforward of End is already an isomorphism, is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)

def nativeD5PublishedCompletedMarkedEndCoordinates :
    let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
    let F := nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split
    End T →ₐ[Local.BaseRing c] Module.End (Local.BaseRing c)
      (Local.BaseRing c × LinearMap.ker F.proj) :=
  nativeActualContractionFreeCoordinatePush (publishedIndependentCompletedContraction K c i hi)
    (nativeD5PublishedCompletedAppTop_isIso K c i hi) j p split

theorem nativeD5PublishedCompletedMarkedEndCoordinates_e0
    (e₀ : End T) (mark : p ≫ j = e₀) :
    let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    let F := nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split
    ∀ x : Local.BaseRing c × LinearMap.ker F.proj,
      nativeD5PublishedCompletedMarkedEndCoordinates K c i hi j p split e₀ x = (x.1, 0) :=
  nativeActualContractionFreeCoordinatePush_reads_original_mark
    (publishedIndependentCompletedContraction K c i hi)
    (nativeD5PublishedCompletedAppTop_isIso K c i hi) j p split e₀ mark

#print axioms nativeD5PublishedCompletedMarkedEndCoordinates
#print axioms nativeD5PublishedCompletedMarkedEndCoordinates_e0
end HigherReconstruction.D5ActualAffine
end
