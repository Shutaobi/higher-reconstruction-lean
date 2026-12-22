import HigherReconstruction.PeifferBridge
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Ordinary noncommutative deletion. The left span of the entire
right orbit eΛ is two-sided and has exactly the sandwich-sum
induction required by QuotientBy. It is not the left span of {e},
and no completion or change to the marked bundle occurs here. -/
noncomputable section
namespace HigherReconstruction.BalancedModel
universe u v w
variable {k : Type u} [CommRing k]
variable {Λ : Type v} [Ring Λ] [Algebra k Λ]
variable {A : Type w} [Ring A] [Algebra k A]

def deletingIdeal (e : Λ) : Ideal Λ :=
  Ideal.span (Set.range (fun x : Λ => e * x))

theorem deletingIdeal_mem_rightOrbit (e x : Λ) : e * x ∈ deletingIdeal e :=
  Ideal.subset_span ⟨x, rfl⟩

theorem deletingIdeal_mem_vertex (e : Λ) : e ∈ deletingIdeal e := by
  have h : e * 1 ∈ deletingIdeal e := deletingIdeal_mem_rightOrbit e 1
  rw [mul_one] at h
  exact h

instance deletingIdeal_isTwoSided (e : Λ) : (deletingIdeal e).IsTwoSided where
  mul_mem_of_left {x} z hx := by
    change x ∈ Submodule.span Λ (Set.range (fun r : Λ => e * r)) at hx
    refine Submodule.closure_induction (p := fun w _ => w * z ∈ deletingIdeal e) ?_ ?_ ?_ hx
    · change (0 : Λ) * z ∈ deletingIdeal e
      rw [zero_mul]
      exact (deletingIdeal e).zero_mem
    · intro u v _ _ hu hv
      change u * z ∈ deletingIdeal e at hu
      change v * z ∈ deletingIdeal e at hv
      change (u + v) * z ∈ deletingIdeal e
      rw [add_mul]
      exact (deletingIdeal e).add_mem hu hv
    · rintro a w ⟨b, rfl⟩
      change (a * (e * b)) * z ∈ deletingIdeal e
      rw [mul_assoc, mul_assoc e b z]
      exact (deletingIdeal e).mul_mem_left a (deletingIdeal_mem_rightOrbit e (b * z))

theorem deletingIdeal_induction (e : Λ) (P : Λ → Prop)
    (zero : P 0) (sandwich : ∀ a b, P (a * e * b))
    (add : ∀ a b, P a → P b → P (a + b)) {x : Λ} (hx : x ∈ deletingIdeal e) : P x := by
  change x ∈ Submodule.span Λ (Set.range (fun r : Λ => e * r)) at hx
  refine Submodule.closure_induction (p := fun z _ => P z) zero (fun a b _ _ => add a b) ?_ hx
  rintro a _ ⟨b, rfl⟩
  change P (a * (e * b))
  rw [← mul_assoc]
  exact sandwich a b

theorem deletingIdeal_le_ker (e : Λ) (q : Λ →ₐ[k] A) (he : q e = 0) :
    deletingIdeal e ≤ RingHom.ker q.toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  apply RingHom.mem_ker.mpr
  change q (e * x) = 0
  rw [map_mul, he, zero_mul]

theorem quotientBy_of_deletingIdeal_ker (e : Λ) (q : Λ →ₐ[k] A) (idem : e * e = e)
    (onto : Function.Surjective q) (ker : RingHom.ker q.toRingHom = deletingIdeal e) :
    QuotientBy q e := by
  refine ⟨idem, ?_, onto, ?_⟩
  · have h : e ∈ RingHom.ker q.toRingHom := ker.symm ▸ deletingIdeal_mem_vertex e
    exact RingHom.mem_ker.mp h
  · intro P zero sandwich add z hz
    have h : z ∈ RingHom.ker q.toRingHom := RingHom.mem_ker.mpr hz
    rw [ker] at h
    exact deletingIdeal_induction e P zero sandwich add h

def deletingQuotient (e : Λ) : Λ →ₐ[k] Λ ⧸ deletingIdeal e :=
  Ideal.Quotient.mkₐ k (deletingIdeal e)

theorem deletingQuotient_quotientBy (e : Λ) (idem : e * e = e) :
    QuotientBy (deletingQuotient (k := k) e) e :=
  quotientBy_of_deletingIdeal_ker e (deletingQuotient (k := k) e) idem
    (Ideal.Quotient.mkₐ_surjective k (deletingIdeal e)) (Ideal.Quotient.mkₐ_ker k (deletingIdeal e))

def deletingQuotientLift (e : Λ) (q : Λ →ₐ[k] A) (he : q e = 0) :
    Λ ⧸ deletingIdeal e →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ q (fun _ hx => RingHom.mem_ker.mp (deletingIdeal_le_ker e q he hx))

theorem deletingQuotientLift_reads (e : Λ) (q : Λ →ₐ[k] A) (he : q e = 0) :
    (deletingQuotientLift e q he).comp (deletingQuotient (k := k) e) = q :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem deletingQuotientLift_unique (e : Λ) (q : Λ →ₐ[k] A) (he : q e = 0)
    (f : Λ ⧸ deletingIdeal e →ₐ[k] A)
    (reads : f.comp (deletingQuotient (k := k) e) = q) :
    f = deletingQuotientLift e q he := by
  apply Ideal.Quotient.algHom_ext k
  exact reads.trans (deletingQuotientLift_reads e q he).symm

#print axioms deletingQuotientLift_unique
#print axioms deletingIdeal_isTwoSided
#print axioms deletingIdeal_induction
#print axioms quotientBy_of_deletingIdeal_ker
#print axioms deletingQuotient_quotientBy
end HigherReconstruction.BalancedModel
end
