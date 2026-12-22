import D5ActualSameBundleDualSignedCech

/-! Positive exactness transfers through the proved comparison of
the actual same bundle and its actual dual. An exact source row is
still required; it is not obtained from the opposite construction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

private theorem actualExact_via_equivs
    {A A' M M' Z Z' : Type*} [Zero Z] [Zero Z']
    (e₀ : A ≃ A') (e₁ : M ≃ M') (e₂ : Z ≃ Z') (hzero : e₂ 0 = 0)
    {f : A → M} {f' : A' → M'} {g : M → Z} {g' : M' → Z'}
    (c₁ : ∀ x, f' (e₀ x) = e₁ (f x)) (c₂ : ∀ y, g' (e₁ y) = e₂ (g y))
    (exactRow : Function.Exact f g) : Function.Exact f' g' := by
  intro y'
  constructor
  · intro hz
    let y := e₁.symm y'
    have hY : e₁ y = y' := e₁.apply_symm_apply y'
    have hy : g y = 0 := e₂.injective
      ((c₂ y).symm.trans ((congrArg g' hY).trans (hz.trans hzero.symm)))
    obtain ⟨x, hx⟩ := (exactRow y).mp hy
    exact ⟨e₀ x, (c₁ x).trans ((congrArg e₁ hx).trans hY)⟩
  · rintro ⟨x', rfl⟩
    obtain ⟨x, rfl⟩ := e₀.surjective x'
    have h : g (f x) = 0 := (exactRow (f x)).mpr ⟨x, rfl⟩
    rw [c₁ x, c₂ (f x), h, hzero]

universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T N : X.Modules}
    {B : Type u} [CommRing B]

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces U N)
  (a : B →+* chartRing (⊤ : X.Opens)) (D : NativeActualDualCechFrame U T N)

include D in
theorem sameActualBundleDualPositive_exact
    (n : ℕ) (h : Function.Exact (P.signedEndDelta a n) (P.signedEndDelta a (n+1))) :
    Function.Exact (Q.signedEndDelta a n) (Q.signedEndDelta a (n+1)) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechEndSlot U N s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) N
  let e (k : ℕ) := P.sameActualBundleDualDegreeEquiv a D k
  exact actualExact_via_equivs (e n).toEquiv (e (n+1)).toEquiv (e (n+2)).toEquiv
    (map_zero (e (n+2))) (P.sameActualBundleDualSignedDelta_commute Q a D n)
    (P.sameActualBundleDualSignedDelta_commute Q a D (n+1)) h

#print axioms sameActualBundleDualPositive_exact
end NativeActualCechLocalizedFaces
end HigherReconstruction.D5ActualAffine
end
