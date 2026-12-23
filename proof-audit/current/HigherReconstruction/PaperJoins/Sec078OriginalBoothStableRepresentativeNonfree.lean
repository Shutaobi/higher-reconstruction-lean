import HigherReconstruction.PeifferEnhanced

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined

open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
universe u v
attribute [local instance] neActual

/-- The original nonfree summand makes the representative of the *same* Booth
target nonfree, even when Rep.T has chosen another MCM representative.  In
particular the two nonfree premises of Model.supported need not be supplied
independently.  Neither a finite global dimension nor an isolated ring is used. -/
theorem originalBoothStableRepresentativeNonfree78
    {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Module.Finite R M] [Nontrivial M] [IsEmpty (Corner R M)]
    {O : Type v} {D : Cat.{u} O} [Cat.Enriched k D]
    (L : Cat.DG k D) (ρ : Cat.Rep k R O) (stable : ρ.StableEnd D)
    (Y : O) {S : AlgebraDG k}
    (b : Booth (full ((C R M).data k)) S)
    (target : Zigzag S (L.endDG Y)) :
    ¬ Module.Free R (ρ.T Y) := by
  classical
  let K := ρ.freeCover Y
  let t₀ := (fullH0 ((C R M).data k)).symm
  let t₁ := LinearEquiv.ofBijective (b.xi.onH 0) (b.comparison 0 le_rfl)
  let e : (C R M).A k ≃ₗ[k] K.stable :=
    (((t₀.trans t₁).trans (target.equiv 0)).trans (L.cohom Y Y 0)).trans (stable Y)
  intro fr
  letI : Module.Free R (ρ.T Y) := fr
  have kill (a : K.stable) : a = 0 := by
    obtain ⟨h,rfl⟩ := K.freePart.mkQ_surjective a
    apply (Submodule.Quotient.mk_eq_zero K.freePart).mpr
    obtain ⟨j,hj⟩ := Module.projective_lifting_property K.π h K.onto
    exact ⟨j,hj⟩
  exact (zero_ne_one : (0 : (C R M).A k) ≠ 1)
    (e.injective ((kill (e 0)).trans (kill (e 1)).symm))

#print axioms originalBoothStableRepresentativeNonfree78
end HigherReconstruction.PeifferBar.Adjoined
end
