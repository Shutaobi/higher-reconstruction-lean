import D5ActualRelativeSectionUnit
import D5ActualCechPullbackSameOpenFixture

/-! Affine base change on the nonempty faces of the genuine ordered atlas,
applied to one semilinear unit of the original T and its actual pullback.
The ring squares must still be the actual scheme pullback ring squares.
The naturality/readback part of the fixture is uniquely fixed by that unit. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

namespace NativeActualCechPullbackData

def ofAffineUnit
    (η : NativeActualRelativeSectionUnit g T T')
    (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
    (sq : ∀ s : Finset (Fin m), s.Nonempty →
      NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY) :
    NativeActualCechPullbackData g U T T' aX aY where
  pullSection s hs := η.chartPullback (nativeAtlasFiniteIntersection U s) (h s hs)
  pullRing := sq
  unitNat := η.nat
  reads s hs x := (η.chartPullback_reads_unit (nativeAtlasFiniteIntersection U s) (h s hs) x).symm

theorem ofAffineUnit_reads
    (η : NativeActualRelativeSectionUnit g T T')
    (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
    (sq : ∀ s : Finset (Fin m), s.Nonempty →
      NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
    (s : Finset (Fin m)) (hs : s.Nonempty) (x : chartSections (nativeAtlasFiniteIntersection U s) T) :
    ((ofAffineUnit η h sq).pullSection s hs).sections x =
      η.nat.app (op (nativeAtlasFiniteIntersection U s)) x :=
  η.chartPullback_reads_unit (nativeAtlasFiniteIntersection U s) (h s hs) x

#print axioms ofAffineUnit
#print axioms ofAffineUnit_reads
end NativeActualCechPullbackData
end HigherReconstruction.D5ActualAffine
end
