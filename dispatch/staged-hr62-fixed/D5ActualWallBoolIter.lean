import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monomial

/-! Keep false as the first (coefficient-polynomial) coordinate and
true as the second. Both original coordinates have literal reads. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (R : Type u) [CommRing R]

def actualWallBoolIterVariable : Bool → Polynomial (Polynomial R)
  | false => Polynomial.C Polynomial.X
  | true => Polynomial.X

def actualWallBoolToIter : MvPolynomial Bool R →+* Polynomial (Polynomial R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C : R →+* Polynomial R))
    (actualWallBoolIterVariable R)

def actualWallBoolInner : Polynomial R →+* MvPolynomial Bool R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X false)

def actualWallIterToBool : Polynomial (Polynomial R) →+* MvPolynomial Bool R :=
  Polynomial.eval₂RingHom (actualWallBoolInner R) (MvPolynomial.X true)

def actualWallBoolIterEquiv : MvPolynomial Bool R ≃+* Polynomial (Polynomial R) := by
  let f := actualWallBoolToIter R
  let g := actualWallIterToBool R
  let i := actualWallBoolInner R
  have hC : f.comp i = Polynomial.C := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [f,i,actualWallBoolToIter,actualWallBoolInner]
    · simp [f,i,actualWallBoolToIter,actualWallBoolInner,actualWallBoolIterVariable]
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro p
      change f (g (Polynomial.C p)) = Polynomial.C p
      have h : g (Polynomial.C p) = i p := Polynomial.eval₂_C _ _
      rw [h]
      exact RingHom.congr_fun hC p
    · simp [f,g,actualWallBoolToIter,actualWallIterToBool,actualWallBoolIterVariable]
  · apply MvPolynomial.ringHom_ext
    · intro a
      simp [f,g,actualWallBoolToIter,actualWallIterToBool,actualWallBoolInner]
    · intro a
      cases a <;> simp [f,g,actualWallBoolToIter,actualWallIterToBool,actualWallBoolInner,
        actualWallBoolIterVariable]

theorem actualWallBoolIterEquiv_C (x : R) :
    actualWallBoolIterEquiv R (MvPolynomial.C x) = Polynomial.C (Polynomial.C x) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem actualWallBoolIterEquiv_false :
    actualWallBoolIterEquiv R (MvPolynomial.X false) = Polynomial.C Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem actualWallBoolIterEquiv_true :
    actualWallBoolIterEquiv R (MvPolynomial.X true) = Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

#print axioms actualWallBoolIterEquiv_C
#print axioms actualWallBoolIterEquiv_false
#print axioms actualWallBoolIterEquiv_true
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
