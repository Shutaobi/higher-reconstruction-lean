import D5ActualPrincipalAtlasOverlapData
import D5ActualCechZeroSlotReadback

/-! Each zero slot is one actual original chart. The pairwise data
for the Čech kernel gluing come from the true principal cover in
that chart, read back on the same original X and T. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ}

def nativeActualCechZeroOverlap_of_principalAtlas
    (T : X.Modules) (U : Fin m → X.Opens) (A : Fin m → CommRingCat.{u})
    (j : ∀ k, Spec (A k) ⟶ X) [∀ k, IsOpenImmersion (j k)]
    (sameChart : ∀ k, U k = (j k).opensRange)
    (d : ∀ k, Fin m → A k)
    (principal : ∀ k i, j k ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d k i))
    (pointT : ∀ k, NativeActualTPointwiseSplit T (U k))
    (s t : Intersection m 0) :
    NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t) := by
  classical
  let hs : ∃ i, s.val = {i} := Finset.card_eq_one.mp s.property
  let ht : ∃ i, t.val = {i} := Finset.card_eq_one.mp t.property
  let si := hs.choose
  let ti := ht.choose
  have rs : s = nativeActualCechZeroSlot si := Subtype.ext hs.choose_spec
  have rt : t = nativeActualCechZeroSlot ti := Subtype.ext ht.choose_spec
  rw [rs, rt, nativeActualCechZeroOpen_mk, nativeActualCechZeroOpen_mk]
  exact nativeActualPrincipalAtlasOverlapData T (U si) (U ti) (j si) (sameChart si)
    (d si ti) (principal si ti) (pointT si)

#print axioms nativeActualCechZeroOverlap_of_principalAtlas
end HigherReconstruction.D5ActualAffine
end
