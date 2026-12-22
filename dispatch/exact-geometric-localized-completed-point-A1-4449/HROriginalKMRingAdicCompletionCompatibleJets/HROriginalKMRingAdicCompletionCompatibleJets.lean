import Mathlib.RingTheory.AdicCompletion.Algebra

/-! The pinned ring adic completion is represented by compatible
ordinary ideal quotients, not an extra completion functor. These
helpers only reconcile its internal submodule quotient convention
with the ordinary ring jet coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

private theorem ringJetSubmodule_eq (n : ℕ) :
    (I^n • ⊤ : Submodule R R) = ((I^n : Ideal R) : Submodule R R) := by
  ext x
  simp

def ringJetTransition {m n : ℕ} (h : m ≤ n) :
    R ⧸ I^n →+* R ⧸ I^m := Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

theorem ringJetEval_compatible {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I R) :
    ringJetTransition I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  change Ideal.Quotient.mk (I^m) (s.val n) = Ideal.Quotient.mk (I^m) (s.val m)
  have H := AdicCompletion.AdicCauchySequence.mk_eq_mk I R h s
  rw [ringJetSubmodule_eq I m] at H
  exact H

theorem ringJetEval_ext (x y : AdicCompletion I R)
    (h : ∀ n, AdicCompletion.evalₐ I n x = AdicCompletion.evalₐ I n y) : x = y := by
  apply Subtype.ext
  funext n
  have H : (I^n • ⊤ : Ideal R) = I^n := by ext a; simp
  exact (Ideal.quotientEquivAlgOfEq R H).injective (h n)

private def ringJetRepresentative (f : ∀ n : ℕ, R ⧸ I^n) (n : ℕ) : R :=
  Classical.choose (Ideal.Quotient.mk_surjective (f n))

private theorem ringJetRepresentative_read (f : ∀ n : ℕ, R ⧸ I^n) (n : ℕ) :
    Ideal.Quotient.mk (I^n) (ringJetRepresentative I f n) = f n :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective (f n))

private def ringJetCauchySequence (f : ∀ n : ℕ, R ⧸ I^n)
    (hf : ∀ {m n}, ∀ h : m ≤ n, ringJetTransition I h (f n) = f m) :
    AdicCompletion.AdicCauchySequence I R :=
  AdicCompletion.AdicCauchySequence.mk I R (ringJetRepresentative I f) (by
    intro n
    change Submodule.Quotient.mk (p := (I^n • ⊤ : Submodule R R)) (ringJetRepresentative I f n) =
      Submodule.Quotient.mk (p := (I^n • ⊤ : Submodule R R)) (ringJetRepresentative I f (n+1))
    rw [ringJetSubmodule_eq I n]
    change Ideal.Quotient.mk (I^n) (ringJetRepresentative I f n) =
      Ideal.Quotient.mk (I^n) (ringJetRepresentative I f (n+1))
    have h := hf (Nat.le_succ n)
    rw [← ringJetRepresentative_read I f (n+1), ← ringJetRepresentative_read I f n] at h
    exact h.symm)

def ringCompletionFromJets (f : ∀ n : ℕ, R ⧸ I^n)
    (hf : ∀ {m n}, ∀ h : m ≤ n, ringJetTransition I h (f n) = f m) : AdicCompletion I R :=
  AdicCompletion.mk I R (ringJetCauchySequence I f hf)

theorem ringCompletionFromJets_read (f : ∀ n : ℕ, R ⧸ I^n)
    (hf : ∀ {m n}, ∀ h : m ≤ n, ringJetTransition I h (f n) = f m) (n : ℕ) :
    AdicCompletion.evalₐ I n (ringCompletionFromJets I f hf) = f n := by
  unfold ringCompletionFromJets
  rw [AdicCompletion.evalₐ_mk]
  exact ringJetRepresentative_read I f n

#print axioms ringJetEval_compatible
#print axioms ringJetEval_ext
#print axioms ringCompletionFromJets_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
