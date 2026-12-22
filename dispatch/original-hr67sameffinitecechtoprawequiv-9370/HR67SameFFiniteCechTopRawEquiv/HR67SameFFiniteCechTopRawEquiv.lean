import HigherReconstruction.HR67SameFFiniteCechTopRawRestrictions
import HigherReconstruction.HR67SameFFiniteCechStructureSlotTopIsoFace

/-! Degreewise R-linear comparison of the raw top-evaluated tuple
with the original section tuple on the same X. The face condition
is the actual top-ΓIso square for arbitrary sections; the finite
signs are the original checked signed-naturality signs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} (f : X ⟶ Spec R)

def nativeSameFFiniteCechTopRawEquiv (n : ℕ) :
    letI : ∀ s, Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
      nativeSameFFiniteCechStructureSlotTopModule f
    letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    Slots (NativeSameFFiniteCechStructureSlotTopSections X) n ≃ₗ[R]
      Slots (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)) n := by
  letI : ∀ s, Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
    nativeSameFFiniteCechStructureSlotTopModule f
  letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  exact actualTraceDiagramDegreeEquiv (B := R) (E := NativeSameFFiniteCechStructureSlotTopSections X)
    (F := NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X))
    (fun s _ => nativeSameFFiniteCechStructureSlotTopLinearEquiv f s) n

theorem nativeSameFFiniteCechTopRawEquiv_delta (n : ℕ)
    (x : Slots (NativeSameFFiniteCechStructureSlotTopSections X) n) :
    letI : ∀ s, Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
      nativeSameFFiniteCechStructureSlotTopModule f
    letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    let E := nativeSameFFiniteCechTopRawRestrictions f
    let D := nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    nativeSameFFiniteCechTopRawEquiv f (n + 1) (delta E.asStrict.edges n x) =
      delta D.asStrict.edges n (nativeSameFFiniteCechTopRawEquiv f n x) := by
  letI : ∀ s, Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
    nativeSameFFiniteCechStructureSlotTopModule f
  letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  exact (actualTraceDiagramDegreeEquiv_delta
    (B := R) (E := NativeSameFFiniteCechStructureSlotTopSections X)
    (F := NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X))
    (nativeSameFFiniteCechTopRawRestrictions f)
    (nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X))
    (fun s _ => nativeSameFFiniteCechStructureSlotTopLinearEquiv f s)
    (fun {_ _} _ _ a y => (nativeSameFFiniteCechStructureSlotTopIso_face X a y).symm) n x).symm

#print axioms nativeSameFFiniteCechTopRawEquiv
#print axioms nativeSameFFiniteCechTopRawEquiv_delta
end HigherReconstruction.D5ActualAffine
end
