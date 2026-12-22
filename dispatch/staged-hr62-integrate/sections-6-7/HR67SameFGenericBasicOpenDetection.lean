import HigherReconstruction.HR67SameFGenericFromOpenIso

/-! The original scheme principal open of a section detects its value
in any genuine integral affine chart. Use the literal Gamma–Spec
coordinate on that chart, without representing the generic-point
arrow as an independent polynomial or affine test scheme. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R]
variable (η : Spec (NativeSameFFractionRing R) ⟶ X)
variable (meet : ∀ B : X.Opens, Set.Nonempty B.1 → Set.range η.base ⊆ B.1)

include meet in
theorem nativeSameFGenericBasicOpen_empty_of_read_zero
    (s : NativeSameFGlobalSectionRing X) (h : η.appTop.hom s = 0) :
    X.basicOpen s = ⊥ := by
  have hbot : η ⁻¹ᵁ (X.basicOpen s) = ⊥ := by
    rw [Scheme.preimage_basicOpen_top]
    change (Spec (NativeSameFFractionRing R)).basicOpen (η.appTop.hom s) = ⊥
    rw [h, Scheme.basicOpen_zero]
  apply le_antisymm _ bot_le
  intro x hx
  exfalso
  let p : Spec (NativeSameFFractionRing R) := ⟨⊥, Ideal.bot_prime⟩
  have hp : η.base p ∈ (X.basicOpen s).1 := meet (X.basicOpen s) ⟨x, hx⟩ ⟨p, rfl⟩
  have hp' : p ∈ η ⁻¹ᵁ (X.basicOpen s) := hp
  rw [hbot] at hp'
  exact hp'

include meet in
theorem nativeSameFGenericChartAppTop_eq_of_read_eq
    {A : CommRingCat.{u}} [IsDomain A] (j : Spec A ⟶ X)
    {s t : NativeSameFGlobalSectionRing X} (h : η.appTop.hom s = η.appTop.hom t) :
    j.appTop.hom s = j.appTop.hom t := by
  let d := s - t
  have hd : η.appTop.hom d = 0 := by
    change η.appTop.hom (s - t) = 0
    rw [map_sub, h, sub_self]
  have hX : X.basicOpen d = ⊥ := nativeSameFGenericBasicOpen_empty_of_read_zero η meet d hd
  have hA : (Spec A).basicOpen (j.appTop.hom d) = ⊥ := by
    rw [← Scheme.preimage_basicOpen_top, hX]
    rfl
  let e : NativeSameFGlobalSectionRing (Spec A) ≃+* A :=
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  have hcoordinate : PrimeSpectrum.basicOpen (e (j.appTop.hom d)) = ⊥ :=
    (AlgebraicGeometry.basicOpen_eq_of_affine' (j.appTop.hom d)).symm.trans hA
  have hz : e (j.appTop.hom d) = 0 := by
    by_contra hn
    let p : PrimeSpectrum A := ⟨⊥, Ideal.bot_prime⟩
    have hp := (PrimeSpectrum.mem_basicOpen (e (j.appTop.hom d)) p).mpr
      (fun h => hn (by simpa [p] using h))
    rw [hcoordinate] at hp
    exact hp
  have hzd : j.appTop.hom d = 0 := e.injective (hz.trans (map_zero e).symm)
  exact sub_eq_zero.mp (by simpa only [d, map_sub] using hzd)

#print axioms nativeSameFGenericBasicOpen_empty_of_read_zero
#print axioms nativeSameFGenericChartAppTop_eq_of_read_eq
end HigherReconstruction.D5ActualAffine
end
