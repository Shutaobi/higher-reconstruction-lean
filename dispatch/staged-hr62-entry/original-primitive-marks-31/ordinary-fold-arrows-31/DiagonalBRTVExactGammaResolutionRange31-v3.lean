import HigherReconstruction.DiagonalBRTVExactGammaShortExactVanishing31
import HigherReconstruction.DiagonalTowerComplex

/-! Syzygy steps on actual ranges of the given differential. This
avoids replacing the chosen resolution by a different complex. -/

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

omit [∀ n : ℤ, Module.Finite R (P.X n)] in
theorem gammaResolutionRange_onto31 (n : ℤ) :
    Function.Surjective (P.d n).rangeRestrict := by
  intro y
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp y.property
  exact ⟨x,Subtype.ext hx⟩

instance gammaResolutionRange_finite31 (n : ℤ) : Module.Finite R (LinearMap.range (P.d n)) :=
  Module.Finite.of_surjective (P.d n).rangeRestrict (gammaResolutionRange_onto31 P n)

include J in
theorem gammaResolutionRange_zeroFromTerm31 (n : ℤ) [Subsingleton (P.X n)] :
    C.IsZero (Γ (LinearMap.range (P.d n))) := by
  letI : Subsingleton (LinearMap.range (P.d n)) := ⟨by
    intro a b
    obtain ⟨x,hx⟩ := gammaResolutionRange_onto31 P n a
    obtain ⟨y,hy⟩ := gammaResolutionRange_onto31 P n b
    exact hx.symm.trans ((congrArg (P.d n).rangeRestrict (Subsingleton.elim x y)).trans hy)⟩
  exact J.originalGamma_subsingleton_zero31 (LinearMap.range (P.d n))

include J in
theorem gammaResolutionRange_zeroStep31 (n : ℤ)
    (hn : ∀ x : P.X (n+1), P.d (n+1) x = 0 → ∃ y : P.X n, P.d n y = x)
    (hPrev : C.IsZero (Γ (LinearMap.range (P.d n))))
    (hTerm : C.IsZero (Γ (P.X (n+1)))) :
    C.IsZero (Γ (LinearMap.range (P.d (n+1)))) := by
  let i := (LinearMap.range (P.d n)).subtype
  let f := (P.d (n+1)).rangeRestrict
  have he (x : P.X (n+1)) : f x = 0 ↔ ∃ y, i y = x := by
    constructor
    · intro hx
      have hz := congrArg Subtype.val hx
      change P.d (n+1) x = 0 at hz
      obtain ⟨z,hz⟩ := hn x hz
      exact ⟨⟨x,⟨z,hz⟩⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,hz⟩ := y.property
      apply Subtype.ext
      change P.d (n+1) y.val = 0
      rw [← hz]
      exact P.dd n z
  exact J.originalGamma_shortExact_zeroThird31 i f Subtype.val_injective
    (gammaResolutionRange_onto31 P (n+1)) he hPrev hTerm

#print axioms gammaResolutionRange_onto31
#print axioms gammaResolutionRange_finite31
#print axioms gammaResolutionRange_zeroFromTerm31
#print axioms gammaResolutionRange_zeroStep31
end HigherReconstruction.FiniteQuotient.ExactImage
end
