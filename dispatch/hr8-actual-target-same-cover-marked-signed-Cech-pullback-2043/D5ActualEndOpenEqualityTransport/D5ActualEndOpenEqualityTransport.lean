import D5ActualGlobalEndAlgebraScalar

/-! Transport along a literal equality of opens of the *same* scheme.
Both mapped rings are the actual section rings with the same top
scalar, and a local End restriction is transported, not replaced.
This handles equality of an inverse finite intersection with the
intersection of the very same inverse opens. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : Type u} [CommRing A]
variable (a : A →+* chartRing (⊤ : X.Opens)) (T : X.Modules)

def nativeActualEndOpenAlgebraCongr {U V : X.Opens} (same : U = V) :
    letI : Algebra A (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra a U T
    letI : Algebra A (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra a V T
    NativeActualEndOnOpen T U ≃ₐ[A] NativeActualEndOnOpen T V := by
  subst V
  letI : Algebra A (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra a U T
  exact { RingEquiv.refl (NativeActualEndOnOpen T U) with commutes' := fun _ => rfl }

theorem nativeActualEndOpenAlgebraCongr_eval {U V : X.Opens} (same : U = V) (f : T ⟶ T) :
    nativeActualEndOpenAlgebraCongr a T same (evalLinear U T f) = evalLinear V T f := by
  subst V
  rfl

def nativeActualOpenDenominatorCongr {U V : X.Opens} (same : U = V)
    (S : Submonoid (X.presheaf.obj (op U))) : Submonoid (X.presheaf.obj (op V)) :=
  same ▸ S

def nativeActualEndFaceCongr {U V U' V' : X.Opens} {h : V ≤ U} (h' : V' ≤ U')
    (sameU : U = U') (sameV : V = V') {S : Submonoid (X.presheaf.obj (op U))}
    (L : NativeActualEndLocalization U V h T S) :
    NativeActualEndLocalization U' V' h' T (nativeActualOpenDenominatorCongr sameU S) := by
  subst U'
  subst V'
  exact L

theorem nativeActualEndFaceCongr_map
    {U V U' V' : X.Opens} {h : V ≤ U} (h' : V' ≤ U') (sameU : U = U') (sameV : V = V')
    {S : Submonoid (X.presheaf.obj (op U))} (L : NativeActualEndLocalization U V h T S)
    (f : NativeActualEndOnOpen T U) :
    (nativeActualEndFaceCongr T h' sameU sameV L).map (nativeActualEndOpenAlgebraCongr a T sameU f) =
      nativeActualEndOpenAlgebraCongr a T sameV (L.map f) := by
  subst U'
  subst V'
  rfl

theorem nativeActualEndOpenAlgebraCongr_roundtrip {U V : X.Opens} (same : U = V) (f : NativeActualEndOnOpen T U) :
    nativeActualEndOpenAlgebraCongr a T same.symm (nativeActualEndOpenAlgebraCongr a T same f) = f := by
  subst V
  rfl

#print axioms nativeActualEndOpenAlgebraCongr_eval
#print axioms nativeActualEndFaceCongr_map
#print axioms nativeActualEndOpenAlgebraCongr_roundtrip
end HigherReconstruction.D5ActualAffine
end
