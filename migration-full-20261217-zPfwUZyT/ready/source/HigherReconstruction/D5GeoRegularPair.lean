import HigherReconstruction.D5GeoCodimension

/-!
# Denominator clearing for the actual singular section

The pair (Y−ξ₁², Z+P/ξ₁²) is regular on R_c, even though its
scheme-theoretic zero set contains an infinitesimal X-direction.
Arbitrary powers have the divisibility property needed for Hartogs.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry


structure RegularPair {R : Type*} [CommRing R] (a b : R) : Prop where
  cancel : Function.Injective (a * ·)
  reduce : ∀ x, a ∣ b*x → a ∣ x

namespace RegularPair
variable {R : Type*} [CommRing R] {a b : R} (h : RegularPair a b)

include h

theorem power_cancel (n : ℕ) : Function.Injective (a^n * ·) := by
  induction n with
  | zero => intro x y e; simpa using e
  | succ n ih =>
    intro x y e
    simp only [pow_succ',mul_assoc] at e
    exact ih (h.cancel e)

theorem power_reduce (n : ℕ) (x : R) (he : a^n ∣ b*x) : a^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at he ⊢
    obtain ⟨z,hz⟩ := h.reduce x (dvd_trans (dvd_mul_right a (a^n)) he)
    obtain ⟨w,hw⟩ := he
    rw [hz,mul_left_comm b a,mul_assoc] at hw
    obtain ⟨u,hu⟩ := ih z ⟨w,h.cancel hw⟩
    exact ⟨u,by rw [hz,hu,mul_assoc]⟩

theorem divides (n m : ℕ) (x : R) (he : a^n ∣ b^m*x) : a^n ∣ x := by
  induction m with
  | zero => simpa using he
  | succ m ih =>
    rw [pow_succ',mul_assoc] at he
    exact ih (h.power_reduce n _ he)

end RegularPair

namespace Height
variable {U : Type*} [CommRing U] {I : Ideal U} {a b : U}

theorem quotient_add (x : U) :
    Ideal.Quotient.mk I a ∣ Ideal.Quotient.mk I x ↔ x ∈ addOne I a := by
  rw [add_one_mem]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨r,?_⟩
    rwa [← map_mul,Ideal.Quotient.eq] at hq
  · rintro ⟨r,hr⟩
    exact ⟨Ideal.Quotient.mk I r,by rw [← map_mul,Ideal.Quotient.eq]; exact hr⟩

theorem quotient_regular (ha : NZ I a) (hb : NZ (addOne I a) b) :
    RegularPair (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) := by
  constructor
  · intro x y h
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at h
    rw [← map_mul,← map_mul,Ideal.Quotient.eq,← mul_sub] at h
    exact Ideal.Quotient.eq.mpr (ha _ h)
  · intro x h
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul,quotient_add] at h
    exact quotient_add _ |>.mpr (hb _ h)

end Height

namespace Local
open Section
variable {K : Type*} [Field K] (c : K)
abbrev BaseRing := S K ⧸ equation c
def dy : BaseRing c := Ideal.Quotient.mk _ (relY c)
def dz : BaseRing c := Ideal.Quotient.mk _ (relZ c)

theorem pair [CharZero K] : RegularPair (dy c) (dz c) :=
  Height.quotient_regular (regular_y c) (regular_z c)

end Local

end HigherReconstruction.D5Contact.Formal.Geometry
