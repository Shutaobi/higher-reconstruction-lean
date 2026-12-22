import D5ActualAffineEndCoverRowMaps

/-! The vertical End arrows use the original covering and pair charts,
and the given open-by-open inclusions after cutting. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v}
variable {B : Type u} [CommRing B]

def NativeOriginalAtlasOverlapData.itsIntersection
    {U V : X.Opens} (D : NativeOriginalAtlasOverlapData T U V) :
    NativeOriginalAtlasOverlapData T (U ⊓ V) (U ⊓ V) :=
  { ring := D.ring
    j := D.j
    immersion := D.immersion
    range := D.range.trans (inf_idem (U ⊓ V)).symm
    locality := D.locality }

def nativeActualEndCoverVertical
    (a : B →+* chartRing (⊤ : X.Opens)) (U V : I → X.Opens) (le : ∀ i, V i ≤ U i)
    (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i)) :
    letI : ∀ i, Module B (NativeActualEndOnOpen T (U i)) :=
      fun i => nativeActualEndOnOpenBaseModule a (U i) T
    letI : ∀ i, Module B (NativeActualEndOnOpen T (V i)) :=
      fun i => nativeActualEndOnOpenBaseModule a (V i) T
    (∀ i, NativeActualEndOnOpen T (U i)) →ₗ[B] (∀ i, NativeActualEndOnOpen T (V i)) := by
  letI (i : I) : Module B (NativeActualEndOnOpen T (U i)) :=
    nativeActualEndOnOpenBaseModule a (U i) T
  letI (i : I) : Module B (NativeActualEndOnOpen T (V i)) :=
    nativeActualEndOnOpenBaseModule a (V i) T
  exact LinearMap.pi fun i => ((D i).chartEndRestrictLinear a (le i)).comp (LinearMap.proj i)

theorem nativeActualEndCoverVertical_apply
    (a : B →+* chartRing (⊤ : X.Opens)) (U V : I → X.Opens) (le : ∀ i, V i ≤ U i)
    (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (f : ∀ i, NativeActualEndOnOpen T (U i)) (i : I) :
    nativeActualEndCoverVertical a U V le D f i = (D i).chartEndRestrictLinear a (le i) (f i) := rfl

#print axioms NativeOriginalAtlasOverlapData.itsIntersection
#print axioms nativeActualEndCoverVertical
#print axioms nativeActualEndCoverVertical_apply
end HigherReconstruction.D5ActualAffine
end
