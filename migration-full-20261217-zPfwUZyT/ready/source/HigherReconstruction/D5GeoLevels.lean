import HigherReconstruction.D5GeoPaths
import Mathlib.RingTheory.Ideal.Operations

/-!
# The joint topology on paths and coefficients

For I=(t), level n means that every coefficient of a path of length
l<n is divisible by t^(n-l). Thus level n corresponds to weight ≥2n
in the auxiliary filtration of the lifting lemma.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R]

theorem cuts_mem (I : Ideal R) (s : List Edge) (f : List Edge → List Edge → R)
    (h : ∀ l r, l ++ r = s → f l r ∈ I) : sumCuts f s ∈ I := by
  induction s generalizing f with
  | nil => exact h [] [] rfl
  | cons a s ih =>
    rw [sumCuts]
    exact I.add_mem (h [] _ rfl) (ih _ fun l r e => h (a::l) r (by simp [e]))

variable (I : Ideal R)

def level (n : ℕ) : Ideal (Paths R) where
  carrier := {x | ∀ v s, coeff (R:=R) v s x ∈ I ^ (n - s.length)}
  zero_mem' := by
    intro v s; rw [map_zero]; exact Ideal.zero_mem _
  add_mem' := by
    intro x y hx hy v s; rw [map_add]; exact Ideal.add_mem _ (hx v s) (hy v s)
  smul_mem' := by
    intro x y hy v s
    change coeff (R:=R) v s (x*y) ∈ _
    rw [coeff_mul]
    apply cuts_mem
    intro l r e
    apply Ideal.mul_mem_left
    apply Ideal.pow_le_pow_right (I:=I) (m:=n-s.length) (n:=n-r.length) _ (hy _ _)
    rw [← e,List.length_append];omega

instance (n : ℕ) : (level I n).IsTwoSided where
  mul_mem_of_left := by
    intro x y hx v s
    rw [coeff_mul]
    apply cuts_mem
    intro l r e
    apply Ideal.mul_mem_right
    apply Ideal.pow_le_pow_right (I:=I) (m:=n-s.length) (n:=n-l.length) _ (hx _ _)
    rw [← e,List.length_append];omega

theorem level_antitone : Antitone (level I) := by
  intro a b h x hx v s
  exact Ideal.pow_le_pow_right (I:=I) (Nat.sub_le_sub_right h _) (hx v s)

theorem level_mul (m n : ℕ) : level I m * level I n ≤ level I (m+n) := by
  apply Ideal.mul_le.mpr
  intro x hx y hy v s
  rw [coeff_mul]
  apply cuts_mem
  intro l r e
  have z := Ideal.mul_mem_mul (hx v l) (hy (finish D v l) r)
  rw [← pow_add] at z
  apply Ideal.pow_le_pow_right (I:=I) _ z
  rw [← e,List.length_append];omega


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
