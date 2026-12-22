import HROriginalKMMaximalPointLocalJet

/-! Naturality of the actual finite local-jet comparison, on the
two ordinary quotient transition maps, not a collection of unrelated
isomorphisms. This is the exact interface for an inverse-limit use. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
universe u
variable {A : Type u} [CommRing A] (J : Ideal A) [J.IsMaximal]

local instance maximalJetPoint_prime : J.IsPrime := (show J.IsMaximal from inferInstance).isPrime

def maximalPointAmbientJetTransition {m n : ℕ} (h : m ≤ n) :
    A ⧸ J^n →+* A ⧸ J^m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

def maximalPointLocalJetTransition {m n : ℕ} (h : m ≤ n) :
    MaximalPointLocalJet J n →+* MaximalPointLocalJet J m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

theorem maximalPointLocalJetEquiv_natural {m n : ℕ} (h : m ≤ n) :
    (maximalPointLocalJetTransition J h).comp (maximalPointLocalJetEquiv J n).toRingHom =
      (maximalPointLocalJetEquiv J m).toRingHom.comp (maximalPointAmbientJetTransition J h) := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  change maximalPointLocalJetTransition J h
      (maximalPointLocalJetEquiv J n (Ideal.Quotient.mk (J^n) x)) =
    maximalPointLocalJetEquiv J m (Ideal.Quotient.mk (J^m) x)
  rw [maximalPointLocalJetEquiv_read, maximalPointLocalJetEquiv_read]
  rfl

#print axioms maximalPointLocalJetEquiv_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
