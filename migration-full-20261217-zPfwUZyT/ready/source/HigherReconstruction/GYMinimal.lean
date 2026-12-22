import HigherReconstruction.GYOrder

/-!
# Minimal presentations preserving radical powers, with no topology postulated
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A minimal presentation by completed words, without any assumption on the target except
its specified unital algebra structure. -/
structure MinPres (k J A : Type u) [Field k] [Ring A] [Algebra k A] where
  ρ : Free k J →ₐ[k] A
  onto : Function.Surjective ρ
  minimal : ∀ x, ρ x = 0 → Van 2 x

theorem jac_ker {W : Series k J} (x : Free k J) :
    πFree W x = 0 ↔ (asFormal x).val ∈ jac (order J) W :=
  Submodule.Quotient.mk_eq_zero (relations W)

def jacPres {W : Series k J} (h : Normal (bouquet J) W) : MinPres k J (JacRing W) where
  ρ := πFree W
  onto := πFree_surjective W
  minimal x hx := Van.iff.mpr (jac_minimal h ((jac_ker x).mp hx))

def freePres (k J : Type u) [Field k] : MinPres k J (Free k J) where
  ρ := AlgHom.id k (Free k J)
  onto := Function.surjective_id
  minimal := by
    intro x hx w _
    change x = 0 at hx
    rw [hx,map_zero]

namespace MinPres

variable (p : MinPres k J A)

def transport (φ : A ≃ₐ[k] B) : MinPres k J B where
  ρ := φ.toAlgHom.comp p.ρ
  onto := φ.surjective.comp p.onto
  minimal x hx := p.minimal x (φ.injective (hx.trans (map_zero φ).symm))

variable [Fintype J]

theorem radical (b : A) :
    b ∈ Ring.jacobson A ↔ ∃ x : Free k J, Van 1 x ∧ p.ρ x = b := by
  let f := p.ρ.toRingHom
  letI : RingHomSurjective f := ⟨p.onto⟩
  have hk : RingHom.ker f ≤ Ring.jacobson (Free k J) := by
    intro x hx
    exact (free_radical x).mpr ((p.minimal x hx).mono (by decide))
  have hm := Ring.map_jacobson_of_ker_le (f:=f) hk
  rw [←hm]
  change (∃ x ∈ Ring.jacobson (Free k J), p.ρ x = b) ↔ _
  simp only [free_radical]

theorem powers (n : ℕ) (b : A) :
    b ∈ (Ring.jacobson A)^n ↔ ∃ x : Free k J, Van n x ∧ p.ρ x = b := by
  have hr : ∀ b, b ∈ Ring.jacobson A ↔
      ∃ a ∈ Ring.jacobson (Free k J), p.ρ a = b := by
    intro b
    simp only [free_radical,p.radical]
  exact (image_powers p.ρ.toRingHom p.onto hr n b).trans
    (by simp only [power_iff];rfl)

theorem map_order {x : Free k J} {n : ℕ} (hx : Van n x) : p.ρ x ∈ (Ring.jacobson A)^n :=
  (p.powers n _).mpr ⟨x,hx,rfl⟩

theorem reflects_small {n : ℕ} (hn : n ≤ 2) (x : Free k J) :
    p.ρ x ∈ (Ring.jacobson A)^n ↔ Van n x := by
  refine ⟨fun hx => ?_,p.map_order⟩
  obtain ⟨y,hy,hxy⟩ := (p.powers _ _).mp hx
  have hg := p.minimal (x-y) (by rw [map_sub,hxy,sub_self])
  have hu := (hg.mono hn).add hy
  rwa [sub_add_cancel] at hu

theorem reflects_radical (x : Free k J) : p.ρ x ∈ Ring.jacobson A ↔ Van 1 x := by
  simpa only [Submodule.pow_one] using p.reflects_small (show 1 ≤ 2 by decide) x

#print axioms jacPres
#print axioms powers
#print axioms reflects_radical
end MinPres
end HigherReconstruction.PCDual.GZ.Jacobi
