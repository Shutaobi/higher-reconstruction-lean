import HigherReconstruction.MHSingle
import HigherReconstruction.HHBlockField

/-!
# Every nonconstant scalar polynomial has a root from the existing affine Nullstellensatz
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open scoped Classical

open Moser Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open MvPolynomial
variable {k : Type} [Field k]

theorem rootCondition (nul : AffineNullstellensatz k) : HHPrimitive.Block.RootCondition k := by
  intro p hp
  let φ : Polynomial k →+* MvPolynomial Unit k := Polynomial.eval₂RingHom C (X ())
  let ψ := eval₂Hom (Polynomial.C : k →+* Polynomial k) (fun _ : Unit => Polynomial.X)
  have e : ψ.comp φ = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ,ψ]
    · simp [φ,ψ]
  let I := Ideal.span ({φ p} : Set (MvPolynomial Unit k))
  by_contra hn
  have hv : 1 ∈ vanishIdeal (zeroSet (I : Set (MvPolynomial Unit k))) := by
    apply mem_vanish.mpr
    intro v h
    have hh : (eval v).comp φ = Polynomial.evalRingHom (v ()) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [φ]
      · simp [φ]
    have h' := h (φ p) (Ideal.mem_span_singleton_self (φ p))
    change ((eval v).comp φ) p = 0 at h'
    rw [hh] at h'
    exact False.elim (hn ⟨v (),h'⟩)
  rw [nul Unit I] at hv
  obtain ⟨n,hn⟩ := hv
  rw [one_pow] at hn
  have hd := map_dvd ψ (Ideal.mem_span_singleton.mp hn)
  change (ψ.comp φ) p ∣ ψ 1 at hd
  rw [e,map_one] at hd
  have ht := Polynomial.natDegree_le_of_dvd hd one_ne_zero
  rw [Polynomial.natDegree_one] at ht
  change p.natDegree ≤ 0 at ht
  exact hp (Nat.eq_zero_of_le_zero ht)

#print axioms rootCondition
end HigherReconstruction.FiniteQuotient.Recognition
