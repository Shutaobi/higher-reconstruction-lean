import HigherReconstruction.PeifferJetEquations
import HigherReconstruction.MoserAlgebraicCorollary

/-! # Affine rationalization
The only external arithmetic input here is Hilbert Nullstellensatz
on every finite affine coordinate set (the same statement as §7).
No existence assumption about points of a transporter is made. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)

open MvPolynomial Moser.AffineZariski Moser.InverseLimit

theorem closed (f t : A) :
    code b '' {g : group k A | g.val f = t} = zeroSet (system b f t) := by
  ext z
  change (∃ g : group k A, g.val f = t ∧ code b g = z) ↔
    ∀ p ∈ system b f t, MvPolynomial.eval z p = 0
  rw [← valid_iff]
  exact (system_eval b b (RingHom.id k) (RingHom.id A)
    (fun _ _ => rfl) (fun _ => rfl) z f t).symm

variable {K : Type w} [Field K] [Algebra k K] {B : Type z} [CommRing B] [Algebra K B]
    (c : Module.Basis ι K B) (j : A →+* B)
    (hr : ∀ (x : A) (i : ι), c.repr (j x) i = algebraMap k K (b.repr x i))
    (hb : ∀ i, j (b i) = c i)

include hr hb in
theorem rational (nul : AffineNullstellensatz k) (f t : A)
    (h : ∃ g : group K B, g.val (j f) = j t) :
    ∃ g : group k A, g.val f = t := by
  obtain ⟨g,hg⟩ := h
  have s := (system_eval b c (algebraMap k K) j hr hb (code c g) f t).mpr
    ((valid_iff _ _ _ _).mpr ⟨g,hg,rfl⟩)
  have a : ∀ p ∈ system b f t, MvPolynomial.aeval (R:=k) (code c g) p = 0 := by
    intro p hp
    rw [aeval_eq_eval₂Hom]
    exact s p hp
  by_contra no
  have imp : ∀ z ∈ zeroSet (system b f t), MvPolynomial.eval z (1 : MvPolynomial (Coord ι) k) = 0 := by
    rw [← closed b f t]
    rintro _ ⟨g,hg,rfl⟩
    exact (no ⟨g,hg⟩).elim
  have bad := domain_vanish (nul _) _ _ a _ imp
  rw [map_one] at bad
  exact one_ne_zero bad

#print axioms closed
#print axioms rational
end Frame
end HigherReconstruction.ContactDescent

