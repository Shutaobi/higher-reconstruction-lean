import D5ActualAffineEndRestrictionCompose

/-! The actual (unoriented) finite chart-pair equalizer maps for End(T).
All module actions come from one contraction base; the pair faces
restrict the very same natural End of the given T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} {W : X.Opens}
variable {B : Type u} [CommRing B]

def nativeActualAffineEndCoverEntry
    (D : NativeOriginalAtlasOverlapData T W W)
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens) (hU : ∀ i, U i ≤ W) :
    letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
    letI : ∀ i, Module B (NativeActualEndOnOpen T (U i)) :=
      fun i => nativeActualEndOnOpenBaseModule a (U i) T
    NativeActualEndOnOpen T W →ₗ[B] (∀ i, NativeActualEndOnOpen T (U i)) := by
  letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
  letI (i : I) : Module B (NativeActualEndOnOpen T (U i)) :=
    nativeActualEndOnOpenBaseModule a (U i) T
  exact LinearMap.pi (fun i => D.chartEndRestrictLinear a (hU i))

def nativeActualAffineEndCoverDifference
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens)
    (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i)) :
    letI : ∀ i, Module B (NativeActualEndOnOpen T (U i)) :=
      fun i => nativeActualEndOnOpenBaseModule a (U i) T
    letI : ∀ p : I × I, Module B (NativeActualEndOnOpen T (U p.1 ⊓ U p.2)) :=
      fun p => nativeActualEndOnOpenBaseModule a (U p.1 ⊓ U p.2) T
    (∀ i, NativeActualEndOnOpen T (U i)) →ₗ[B]
      (∀ p : I × I, NativeActualEndOnOpen T (U p.1 ⊓ U p.2)) := by
  letI (i : I) : Module B (NativeActualEndOnOpen T (U i)) :=
    nativeActualEndOnOpenBaseModule a (U i) T
  letI (p : I × I) : Module B (NativeActualEndOnOpen T (U p.1 ⊓ U p.2)) :=
    nativeActualEndOnOpenBaseModule a (U p.1 ⊓ U p.2) T
  exact LinearMap.pi fun p =>
    ((D p.1).chartEndRestrictLinear a (show U p.1 ⊓ U p.2 ≤ U p.1 from inf_le_left)).comp
        (LinearMap.proj p.1) -
      ((D p.2).chartEndRestrictLinear a (show U p.1 ⊓ U p.2 ≤ U p.2 from inf_le_right)).comp
        (LinearMap.proj p.2)

theorem nativeActualAffineEndCoverEntry_apply
    (D : NativeOriginalAtlasOverlapData T W W)
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens) (hU : ∀ i, U i ≤ W)
    (f : NativeActualEndOnOpen T W) (i : I) :
    nativeActualAffineEndCoverEntry D a U hU f i = D.chartEndRestrictLinear a (hU i) f := rfl

theorem nativeActualAffineEndCoverDifference_apply
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens)
    (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (f : ∀ i, NativeActualEndOnOpen T (U i)) (p : I × I) :
    nativeActualAffineEndCoverDifference a U D f p =
      (D p.1).chartEndRestrictLinear a (show U p.1 ⊓ U p.2 ≤ U p.1 from inf_le_left) (f p.1) -
      (D p.2).chartEndRestrictLinear a (show U p.1 ⊓ U p.2 ≤ U p.2 from inf_le_right) (f p.2) :=
  rfl

#print axioms nativeActualAffineEndCoverEntry
#print axioms nativeActualAffineEndCoverDifference
#print axioms nativeActualAffineEndCoverEntry_apply
#print axioms nativeActualAffineEndCoverDifference_apply
end HigherReconstruction.D5ActualAffine
end
