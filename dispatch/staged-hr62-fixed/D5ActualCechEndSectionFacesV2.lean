import D5ActualAtlasFinitePrincipalIntersections
import D5ActualCechNonemptyFaces
import D5ActualSectionsEndFaceComposition

/-! The ordered Čech slots use endomorphisms of sections of the same
given T on the literal intersections. All nonempty faces are computed
from actual ring and module restrictions, with no transfer from a
different sheaf or new chart module. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ}

abbrev NativeActualCechEndSlot (U : Fin m → X.Opens) (T : X.Modules)
    (s : Finset (Fin m)) :=
  NativeActualEndOnOpen T (nativeAtlasFiniteIntersection U s)

structure NativeActualCechLocalizedFaces (U : Fin m → X.Opens) (T : X.Modules) where
  denominators : ∀ {s t : Finset (Fin m)}, s.Nonempty → s ⊆ t →
    Submonoid (chartRing (nativeAtlasFiniteIntersection U s))
  ringLoc : ∀ {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t),
    NativeActualRingLocalizes (nativeAtlasFiniteIntersection U s)
      (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h)
      (denominators hs h)
  modLoc : ∀ {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t),
    NativeActualModuleLocalizes (nativeAtlasFiniteIntersection U s)
      (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h)
      T (denominators hs h)
  fin : ∀ (s : Finset (Fin m)), s.Nonempty →
    Module.Finite (chartRing (nativeAtlasFiniteIntersection U s))
      (chartSections (nativeAtlasFiniteIntersection U s) T)
  proj : ∀ (s : Finset (Fin m)), s.Nonempty →
    Module.Projective (chartRing (nativeAtlasFiniteIntersection U s))
      (chartSections (nativeAtlasFiniteIntersection U s) T)

namespace NativeActualCechLocalizedFaces
variable {U : Fin m → X.Opens} {T : X.Modules} (P : NativeActualCechLocalizedFaces U T)

def face {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t) :
    NativeActualEndLocalization (nativeAtlasFiniteIntersection U s)
      (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h)
      T (P.denominators hs h) :=
  nativeActualFiniteProjectiveEndLocalization _ _ _ T (P.denominators hs h) (P.ringLoc hs h)
    (P.modLoc hs h) (P.fin s hs) (P.proj s hs)

variable {B : Type u} [CommRing B] (a : B →+* chartRing (⊤ : X.Opens))

def nonemptyRestrictions :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    NonemptyStrictRestrictions (B:=B) (E:=NativeActualCechEndSlot U T) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  refine
    { restrict := fun {s t} hs h => nativeActualEndLocalization_baseLinear a
        (nativeAtlasFiniteIntersection U s) (nativeAtlasFiniteIntersection U t)
        (nativeAtlasFiniteIntersection_subset U h) T (P.face hs h)
      trans := ?_ }
  intro s t v hs ht h₁ h₂ f
  exact nativeActualEndLocalization_comp (nativeAtlasFiniteIntersection U s)
    (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection U v)
    (nativeAtlasFiniteIntersection_subset U h₁) (nativeAtlasFiniteIntersection_subset U h₂)
    T _ _ _ (P.face hs h₁) (P.face ht h₂) (P.face hs (h₁.trans h₂))
    (P.ringLoc hs (h₁.trans h₂)) (P.modLoc hs (h₁.trans h₂)) f

theorem nonemptyRestrictions_reads_actualSheafEnd {s t : Finset (Fin m)}
    (hs : s.Nonempty) (h : s ⊆ t) (f : T ⟶ T) :
    letI : ∀ v, Module B (NativeActualCechEndSlot U T v) := fun v =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U v) T
    (P.nonemptyRestrictions a).restrict hs h (evalLinear (nativeAtlasFiniteIntersection U s) T f) =
      evalLinear (nativeAtlasFiniteIntersection U t) T f :=
  nativeActualEndLocalization_reads_actualSheafEnd (nativeAtlasFiniteIntersection U s)
    (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h) T
    (P.denominators hs h) (P.ringLoc hs h) (P.modLoc hs h) f (P.face hs h)

theorem actualCech_delta_square (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    let R := (P.nonemptyRestrictions a).asStrict
    (delta R.edges (n+1)).comp (delta R.edges n) = 0 := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  exact (P.nonemptyRestrictions a).nonempty_original_delta_square n

#print axioms face
#print axioms nonemptyRestrictions
#print axioms nonemptyRestrictions_reads_actualSheafEnd
#print axioms actualCech_delta_square
end NativeActualCechLocalizedFaces
end HigherReconstruction.D5ActualAffine
end
