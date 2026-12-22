import D5ActualSameBundleDualCechFaces
import D5ActualCechSignedFaceNaturality
import D5ActualCechSignedTraceComparison

/-! The same original bundle and its specified actual dual have
linearly equivalent ordered endomorphism cochains. Compatibility
comes from their actual evaluation reads; taking the opposite only
changes multiplication, not any ordered Čech sign. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T N : X.Modules}
  {B : Type u} [CommRing B]

structure NativeActualDualCechFrame (U : Fin m → X.Opens) (T N : X.Modules) where
  atFace (s : Finset (Fin m)) (_ : s.Nonempty) :
    NativeActualChartDualFrame (nativeAtlasFiniteIntersection U s) N T
  evaluation {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (y : chartSections (nativeAtlasFiniteIntersection U s) N)
    (x : chartSections (nativeAtlasFiniteIntersection U s) T) :
    atFace t ht (nativeActualSectionsRestriction _ _ (nativeAtlasFiniteIntersection_subset U h) N y)
      (nativeActualSectionsRestriction _ _ (nativeAtlasFiniteIntersection_subset U h) T x) =
      (X.presheaf.map (homOfLE (nativeAtlasFiniteIntersection_subset U h)).op).hom (atFace s hs y x)

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces U N)
  (a : B →+* chartRing (⊤ : X.Opens)) (D : NativeActualDualCechFrame U T N)

def sameActualBundleDualSlotEquiv (s : Finset (Fin m)) (hs : s.Nonempty) :
    letI : Module B (NativeActualCechEndSlot U T s) :=
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    letI : Module B (NativeActualCechEndSlot U N s) :=
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) N
    NativeActualCechEndSlot U T s ≃ₗ[B] NativeActualCechEndSlot U N s := by
  let W := nativeAtlasFiniteIntersection U s
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra B R := (nativeActualOpenBaseScalar a W).toAlgebra
  letI : Module B (NativeActualCechEndSlot U T s) := nativeActualEndOnOpenBaseModule a W T
  letI : Module B (NativeActualCechEndSlot U N s) := nativeActualEndOnOpenBaseModule a W N
  letI : IsScalarTower B R (NativeActualCechEndSlot U T s) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower B R (NativeActualCechEndSlot U N s) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e := (MulOpposite.opLinearEquiv R).trans (P.actualFace_dualChartEnd s hs (D.atFace s hs)).toLinearEquiv
  exact e.restrictScalars B

def sameActualBundleDualDegreeEquiv (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    letI : ∀ s, Module B (NativeActualCechEndSlot U N s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) N
    Slots (NativeActualCechEndSlot U T) n ≃ₗ[B] Slots (NativeActualCechEndSlot U N) n := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechEndSlot U N s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) N
  exact actualTraceDiagramDegreeEquiv (P.sameActualBundleDualSlotEquiv a D) n

theorem sameActualBundleDualSignedDelta_commute
    (n : ℕ) (x : Slots (NativeActualCechEndSlot U T) n) :
    Q.signedEndDelta a n (P.sameActualBundleDualDegreeEquiv a D n x) =
      P.sameActualBundleDualDegreeEquiv a D (n+1) (P.signedEndDelta a n x) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechEndSlot U N s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) N
  exact actualTraceDiagramDegreeEquiv_delta (P.nonemptyRestrictions a) (Q.nonemptyRestrictions a)
    (P.sameActualBundleDualSlotEquiv a D)
    (fun {s t} hs ht h f =>
      P.actualDualFace_commutes Q hs h (D.atFace s hs) (D.atFace t ht) (D.evaluation hs ht h) f) n x

#print axioms sameActualBundleDualSlotEquiv
#print axioms sameActualBundleDualSignedDelta_commute
end NativeActualCechLocalizedFaces
end HigherReconstruction.D5ActualAffine
end
