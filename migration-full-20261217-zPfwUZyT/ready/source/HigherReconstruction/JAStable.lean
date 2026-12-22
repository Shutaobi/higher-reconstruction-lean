import HigherReconstruction.D5GeoSerre
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# A bounded denominator for all powers in the fraction field implies integrality
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

open Polynomial
variable [IsDomain R]
local notation "K" => FractionRing R
local notation "ι" => algebraMap R (FractionRing R)

/-- Numerators representable with a single denominator and a polynomial
of degree at most n. We take the ACC on these ideals of R, not on K. -/
def numerators (a : R) (z : K) (n : ℕ) : Ideal R where
  carrier := {x | ∃ f : R[X], f.natDegree ≤ n ∧ ι x = ι a * f.eval₂ ι z}
  zero_mem' := ⟨0,by simp,by rw [map_zero,eval₂_zero,mul_zero]⟩
  add_mem' := by
    rintro x y ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
    exact ⟨p+q,(natDegree_add_le p q).trans (max_le hp hq),by rw [map_add,ep,eq,eval₂_add,mul_add]⟩
  smul_mem' := by
    rintro c x ⟨p,hp,ep⟩
    exact ⟨C c * p,(natDegree_C_mul_le c p).trans hp,by
      rw [smul_eq_mul,map_mul,ep,eval₂_mul,eval₂_C,mul_left_comm]⟩

variable [IsNoetherianRing R]

theorem power_integral (a : R) (ha : a ≠ 0) (z : K)
    (bounded : ∀ n : ℕ, ∃ r : R, ι r = ι a * z^n) :
    ∃ f : R[X], f.Monic ∧ f.eval₂ ι z = 0 := by
  let t : ℕ →o Ideal R := {
    toFun := numerators a z
    monotone' := by
      rintro n m h x ⟨p,hp,e⟩
      exact ⟨p,hp.trans h,e⟩ }
  obtain ⟨n,h⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) t
  obtain ⟨r,hr⟩ := bounded (n+1)
  have mem : r ∈ t n := by
    rw [h (n+1) (Nat.le_succ _)]
    exact ⟨X^(n+1),natDegree_X_pow_le _,by rwa [eval₂_X_pow]⟩
  obtain ⟨p,hp,ep⟩ := mem
  have d : p.degree < (↑(n+1 : ℕ) : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast Nat.lt_succ_of_le hp
  have nz : ι a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
  exact ⟨X^(n+1)-p,monic_X_pow_sub d,by
    rw [eval₂_sub,eval₂_X_pow,sub_eq_zero]
    exact mul_left_cancel₀ nz (hr.symm.trans ep)⟩

theorem fractions (H : Normal R) (P : Ideal R) {a y : R} (ha : a ∈ P) (nz : a ≠ 0)
    (inc : ∀ b ∈ P, ∃ t ∈ P, b*y = a*t) : a ∣ y := by
  let z : K := ι y / ι a
  have nonzero : ι a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr nz
  have ey : ι a * z = ι y := mul_div_cancel₀ _ nonzero
  have bounded (n : ℕ) : ∃ r ∈ P, ι r = ι a * z^n := by
    induction n with
    | zero => exact ⟨a,ha,by rw [pow_zero,mul_one]⟩
    | succ n ih =>
      obtain ⟨r,hr,eq⟩ := ih
      obtain ⟨t,ht,et⟩ := inc r hr
      refine ⟨t,ht,?_⟩
      apply mul_left_cancel₀ nonzero
      rw [←map_mul,←et,map_mul,pow_succ,←mul_assoc (ι a) (z^n),←eq,mul_left_comm (ι a),ey]
  obtain ⟨f,p,q⟩ := power_integral a nz z (fun n => let h := bounded n; ⟨_,h.choose_spec.2⟩)
  obtain ⟨t,ht⟩ := H.2 z f p q
  exact ⟨t,(IsFractionRing.injective R K) (by rw [map_mul,ht,ey])⟩

#print axioms power_integral
#print axioms fractions
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

