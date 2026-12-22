import HigherReconstruction.PeifferStable

/-!
# §7.4 intrinsic residue character, independent of the chosen list coordinate
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 85000
variable {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)
local notation "𝔪" => maximalIdeal R
local notation "ϵ" => ((1:R),(0:M))

/-- A split local character on the ordinary algebra. No character is
imposed on the original endomorphism ring. -/
structure Character (k A : Type u) [Field k] [Ring A] [Algebra k A] where
  χ : A →ₐ[k] k
  units : ∀ x : A, IsUnit x ↔ χ x ≠ 0

namespace Character
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

theorem canonical (p : Character k A) (q : A →ₐ[k] k) : p.χ = q := by
  ext x
  let z := x - algebraMap k A (q x)
  have h : ¬ IsUnit z := by
    intro b
    have u : q z ≠ 0 := (b.map q).ne_zero
    exact u (by unfold z; rw [map_sub,q.commutes];exact sub_self _)
  rw [p.units,not_not] at h
  unfold z at h
  rw [map_sub,p.χ.commutes,sub_eq_zero] at h
  exact h

instance : Subsingleton (Character k A) where
  allEq p q := by
    have e := p.canonical q.χ
    cases p;cases q;cases e;rfl

def along (p : Character k A) (e : B ≃ₐ[k] A) : Character k B where
  χ := p.χ.comp e.toAlgHom
  units x := by
    change IsUnit x ↔ p.χ (e x) ≠ 0
    rw [←p.units]
    exact ⟨fun h => h.map e,fun h => by simpa only [AlgEquiv.symm_apply_apply] using h.map e.symm⟩

#print axioms canonical
#print axioms along
end Character
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

