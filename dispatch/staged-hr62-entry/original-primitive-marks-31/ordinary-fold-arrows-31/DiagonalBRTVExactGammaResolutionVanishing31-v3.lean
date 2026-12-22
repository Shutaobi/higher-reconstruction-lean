import HigherReconstruction.DiagonalBRTVExactGammaResolutionRange31

/-! Below degree zero, the exact bounded original resolution gives a
finite chain of genuine short exact sequences. The augmentation
codomain itself is therefore killed by the original Γ. -/

noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExactImage
open HigherReconstruction.Periodic DiagonalTower
universe u v
variable {R : Type u} [CommRing R] {O : Type v} {C : Cat.{u} O}
variable {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], O}
variable (J : ExactImage R C Γ) (P : Cochain.{u,u} R)
  [∀ n : ℤ, Module.Finite R (P.X n)]
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

include J in
theorem gammaResolutionRange_zeroBelow31 (lo : ℤ)
    (hOut : ∀ i : ℤ, i < lo → Subsingleton (P.X i))
    (hExact : ∀ n : ℤ, n+1 < 0 → ∀ x : P.X (n+1),
      P.d (n+1) x = 0 → ∃ y : P.X n, P.d n y = x)
    (hTerm : ∀ i : ℤ, C.IsZero (Γ (P.X i))) (n : ℤ) (hn : n < 0) :
    C.IsZero (Γ (LinearMap.range (P.d n))) := by
  by_cases h : n < lo
  · letI := hOut n h
    exact J.gammaResolutionRange_zeroFromTerm31 P n
  · have walk : ∀ j : ℕ, lo-1+(j:ℤ)<0 →
        C.IsZero (Γ (LinearMap.range (P.d (lo-1+(j:ℤ))))) := by
      intro j
      induction j with
      | zero =>
        intro _
        have e : lo-1+((0:ℕ):ℤ) = lo-1 := by omega
        rw [e]
        letI := hOut (lo-1) (by omega)
        exact J.gammaResolutionRange_zeroFromTerm31 P (lo-1)
      | succ j ih =>
        intro hPos
        have e : lo-1+((j+1:ℕ):ℤ) = (lo-1+(j:ℤ))+1 := by omega
        rw [e] at hPos ⊢
        exact J.gammaResolutionRange_zeroStep31 P (lo-1+(j:ℤ))
          (hExact _ hPos) (ih (by omega)) (hTerm _)
    let j := (n-(lo-1)).toNat
    have e : lo-1+(j:ℤ)=n := by
      dsimp only [j]
      rw [Int.toNat_of_nonneg (show 0 ≤ n-(lo-1) by omega)]
      omega
    exact Eq.mp (congrArg (fun a : ℤ => C.IsZero (Γ (LinearMap.range (P.d a)))) e)
      (walk j (by rw [e]; exact hn))

include J in
theorem originalGamma_zero_of_augmentedResolution31 (lo : ℤ)
    (hOut : ∀ i : ℤ, i < lo → Subsingleton (P.X i))
    (hExact : ∀ n : ℤ, n+1 < 0 → ∀ x : P.X (n+1),
      P.d (n+1) x = 0 → ∃ y : P.X n, P.d n y = x)
    (hTerm : ∀ i : ℤ, C.IsZero (Γ (P.X i)))
    {K : Type u} [AddCommGroup K] [Module R K] [Module.Finite R K]
    (q : P.X 0 →ₗ[R] K) (hq : Function.Surjective q)
    (he : ∀ x : P.X 0, q x = 0 ↔ ∃ y : P.X (-1), P.d (-1) y = x) :
    C.IsZero (Γ K) := by
  let i : (LinearMap.range (P.d (-1))) →ₗ[R] P.X 0 := (LinearMap.range (P.d (-1))).subtype
  have hi (x : P.X 0) : q x = 0 ↔ ∃ y, i y = x := by
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (he x).mp hx
      exact ⟨⟨x,⟨y,hy⟩⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact (he _).mpr y.property
  exact J.originalGamma_shortExact_zeroThird31 i q Subtype.val_injective hq hi
    (J.gammaResolutionRange_zeroBelow31 P lo hOut hExact hTerm (-1) (by decide)) (hTerm 0)

#print axioms gammaResolutionRange_zeroBelow31
#print axioms originalGamma_zero_of_augmentedResolution31
end HigherReconstruction.FiniteQuotient.ExactImage
end
