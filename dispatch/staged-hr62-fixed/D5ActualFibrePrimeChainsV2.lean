import HigherReconstruction.D5GeoPrimeChains
import Mathlib.Algebra.MvPolynomial.CommRing

/-! An exact prime-chain comparison. A map surjective up to a unit
retains strict ideal inclusions. If it kills a nonzero element of
a domain, the contracted chain can be preceded by the zero prime. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height

universe u v
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

def UnitScaledSurjective (f : R →+* A) : Prop :=
  ∀ a : A, ∃ x s : R, IsUnit (f s) ∧ a * f s = f x

theorem unitScaled_of_surjective (f : R →+* A) (h : Function.Surjective f) :
    UnitScaledSurjective f := by
  intro a
  obtain ⟨x, hx⟩ := h a
  refine ⟨x, 1, ?_, ?_⟩
  · rw [map_one]
    exact isUnit_one
  · rw [map_one, mul_one]
    exact hx.symm

theorem comap_le_reflect_unitScaled (f : R →+* A) (hf : UnitScaledSurjective f)
    {I J : Ideal A} (h : I.comap f ≤ J.comap f) : I ≤ J := by
  intro a ha
  obtain ⟨x, s, ⟨u, hu⟩, hx⟩ := hf a
  have hI : x ∈ I.comap f := by
    change f x ∈ I
    rw [← hx]
    exact I.mul_mem_right _ ha
  have hJ : a * f s ∈ J := by
    rw [hx]
    exact h hI
  have hc := J.mul_mem_right ((u⁻¹ : Aˣ) : A) hJ
  rw [mul_assoc, ← hu, Units.mul_inv, mul_one] at hc
  exact hc

theorem strictMono_comap_unitScaled (f : R →+* A) (hf : UnitScaledSurjective f) :
    StrictMono (fun I : Ideal A => I.comap f) := by
  intro I J h
  refine lt_of_le_not_ge (Ideal.comap_mono h.le) ?_
  intro h'
  exact (not_le_of_gt h) (comap_le_reflect_unitScaled f hf h')

theorem no_two_of_killed_nonzero [IsDomain R] (f : R →+* A)
    (hf : UnitScaledSurjective f)
    (upper : ∀ P : Ideal R, P.IsPrime → ¬ Three ⊥ P)
    {g : R} (hg : g ≠ 0) (hzero : f g = 0)
    (P : Ideal A) (hP : P.IsPrime) : ¬ Two ⊥ P := by
  rintro ⟨Q, hQ, hQP, S, hS, _, hSQ⟩
  have hSg : g ∈ S.comap f := by
    change f g ∈ S
    rw [hzero]
    exact S.zero_mem
  have hbot : (⊥ : Ideal R) < S.comap f := by
    refine lt_of_le_not_ge bot_le ?_
    intro h
    have hz : g ∈ (⊥ : Ideal R) := h hSg
    have hgz : g = 0 := by simpa only [Submodule.mem_bot] using hz
    exact hg hgz
  have hmono := strictMono_comap_unitScaled f hf
  exact upper (P.comap f) (hP.comap f)
    ⟨Q.comap f, hQ.comap f, hmono hQP, S.comap f, hS.comap f, hmono hSQ,
      ⊥, Ideal.bot_prime, le_rfl, hbot⟩

/-- The sole optional external input in the geometric-fibre dimension
step. For a field, the dimension of every maximal-ideal localization
of the two-variable polynomial ring is two (Stacks 00OQ); the finite
prime chain statement is the height interpretation (00KD). -/
def ActualPolynomialFibreDimensionTwo (F : Type u) [Field F] : Prop :=
  ∀ P : Ideal (MvPolynomial Bool F), P.IsPrime → ¬ Three ⊥ P

#print axioms unitScaled_of_surjective
#print axioms comap_le_reflect_unitScaled
#print axioms strictMono_comap_unitScaled
#print axioms no_two_of_killed_nonzero
end HigherReconstruction.D5Contact.Formal.Geometry.Height
