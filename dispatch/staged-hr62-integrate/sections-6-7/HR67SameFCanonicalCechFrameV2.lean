import HigherReconstruction.HR67SameFCanonicalFrame
import D5ActualAtlasFinitePrincipalIntersections
import D5ActualCechSignedFaceNaturality

/-! # Actual canonical-to-structure cochains for the same contraction

The two coefficient diagrams are sections of the two actual sheaves
on the same finite intersections. The frame is induced by one global
sheaf isomorphism. No Čech-to-derived comparison is built here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
    (f : X ⟶ Spec R) (U : Fin m → X.Opens)

abbrev NativeSameFSectionSlot (T : X.Modules) (s : Finset (Fin m)) : Type u :=
  ↥(chartSections (nativeAtlasFiniteIntersection U s) T)

abbrev nativeSameFSectionSlotModule (T : X.Modules) (s : Finset (Fin m)) :
    Module R (NativeSameFSectionSlot U T s) :=
  nativeSameFSectionsModule f (nativeAtlasFiniteIntersection U s) T

def nativeSameFCechSectionRestrictions (T : X.Modules) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U T s) :=
      nativeSameFSectionSlotModule f U T
    NonemptyStrictRestrictions (B := R) (E := NativeSameFSectionSlot U T) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U T s) :=
    nativeSameFSectionSlotModule f U T
  refine { restrict := fun {s t} _ h => nativeSameFSectionsRestriction f
              (nativeAtlasFiniteIntersection U s) (nativeAtlasFiniteIntersection U t)
              (nativeAtlasFiniteIntersection_subset U h) T
           trans := ?_ }
  intro s t v _ _ h j x
  simp only [nativeSameFSectionsRestriction_apply]
  simpa only [nativeActualSectionsRestriction_apply] using
    (nativeActualSectionsRestriction_comp_apply
      (nativeAtlasFiniteIntersection U s) (nativeAtlasFiniteIntersection U t)
      (nativeAtlasFiniteIntersection U v)
      (nativeAtlasFiniteIntersection_subset U h)
      (nativeAtlasFiniteIntersection_subset U j) T x).symm

variable {L : X.Modules} (e : nativeStructureModule X ≅ L)

def nativeSameFCanonicalCechFrame (n : ℕ) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    Slots (NativeSameFSectionSlot U L) n ≃ₗ[R]
      Slots (NativeSameFSectionSlot U (nativeStructureModule X)) n := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  exact actualTraceDiagramDegreeEquiv (B := R) (E := NativeSameFSectionSlot U L)
    (F := NativeSameFSectionSlot U (nativeStructureModule X))
    (fun s _ => nativeSameFCanonicalFrame f e (nativeAtlasFiniteIntersection U s)) n

/-- At n=0 this is the `JEAugment.Cover.comm₀` equality on true cochains;
n+1 gives its `comm n`. The signs are those of the existing finite
ordered-face differential, not transported-in by definition. -/
theorem nativeSameFCanonicalCechFrame_comm (n : ℕ) (x : Slots (NativeSameFSectionSlot U L) n) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    nativeSameFCanonicalCechFrame f U e (n+1)
        (delta (nativeSameFCechSectionRestrictions f U L).asStrict.edges n x) =
      delta (nativeSameFCechSectionRestrictions f U (nativeStructureModule X)).asStrict.edges n
        (nativeSameFCanonicalCechFrame f U e n x) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  exact (actualTraceDiagramDegreeEquiv_delta (B := R) (E := NativeSameFSectionSlot U L)
    (F := NativeSameFSectionSlot U (nativeStructureModule X))
    (nativeSameFCechSectionRestrictions f U L)
    (nativeSameFCechSectionRestrictions f U (nativeStructureModule X))
    (fun s _ => nativeSameFCanonicalFrame f e (nativeAtlasFiniteIntersection U s))
    (fun {s t} _ _ h y => (nativeSameFCanonicalFrame_restrict f e
      (nativeAtlasFiniteIntersection U s) (nativeAtlasFiniteIntersection U t)
      (nativeAtlasFiniteIntersection_subset U h) y).symm) n x).symm

#print axioms nativeSameFCechSectionRestrictions
#print axioms nativeSameFCanonicalCechFrame_comm
end HigherReconstruction.D5ActualAffine
end
