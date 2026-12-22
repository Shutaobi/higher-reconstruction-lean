import HigherReconstruction.D5GeoCentral

/-!
# Exact substitution t ↦ t+u with u²=t²u=0

The calculation takes place in a commutative ring, later the literal
centre of the completed path quotient. It uses congruence of polynomial
evaluation modulo the principal ideals (u) and (t+u); no topological
power-series evaluation theorem is used for the arc polynomial.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Shift
open Singular
variable {K S : Type*} [Field K] [CommRing S]

def core (η : K →+* S) (T : S) (c : K) (a b d e f : ℤ) : S :=
  arcCore η T a + η c*T^5*((arcCore η T b*arcCore η T d)*
    (arcCore η T e*arcCore η T f))

theorem core_map {B : Type*} [CommRing B] (φ : S →+* B)
    (η : K →+* S) (T : S) (c : K) (a b d e f : ℤ) :
    φ (core η T c a b d e f) = core (φ.comp η) (φ T) c a b d e f := by
  simp [core,map_arcCore]

theorem core_congr (η : K →+* S) (T U : S) (c : K) (a b d e f : ℤ) :
    U ∣ core η (T+U) c a b d e f - core η T c a b d e f := by
  let J := Ideal.span ({U} : Set S)
  have h : Ideal.Quotient.mk J U = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,core_map,core_map,map_add,h,add_zero,sub_self]

theorem core_const (η : K →+* S) (T : S) (c : K) (a b d e f : ℤ) :
    T ∣ core η T c a b d e f - η (a:K) := by
  simpa [core,arcCore] using core_congr η 0 T c a b d e f

theorem eval (t u x y z : S) (hu : u^2=0) (ht : t^2*u=0)
    (h₀ : u ∣ y-x) (h₁ : t+u ∣ y-z) :
    (t+u)^2*y = t^2*x + 2*t*u*z := by
  obtain ⟨a,ha⟩ := h₀
  obtain ⟨b,hb⟩ := h₁
  have h : t^2*y=t^2*x := by
    rw [← sub_eq_zero,← mul_sub,ha,← mul_assoc,ht,zero_mul]
  have h' : t*u*y=t*u*z := by
    rw [← sub_eq_zero,← mul_sub,hb,← mul_assoc,
      show t*u*(t+u) = t^2*u+t*u^2 by ring,hu,ht,mul_zero,zero_add,zero_mul]
  rw [add_sq,hu,add_zero,add_mul,h,mul_assoc 2,mul_assoc 2,h',← mul_assoc,← mul_assoc]

theorem evaluate (η : K →+* S) (t u : S) (c : K) (a b d e f : ℤ)
    (hu : u^2=0) (ht : t^2*u=0) :
    rootCore η (t+u) c a b d e f = rootCore η t c a b d e f + 2*t*u*η (a:K) :=
  eval t u _ _ _ hu ht (core_congr η t u c a b d e f) (core_const η _ c a b d e f)

theorem cartan (η : K →+* S) (t u : S) (c : K) (hu : u^2=0) (ht : t^2*u=0) (i : V) :
    Weyl.cartanArc η (t+u) c i = Weyl.cartanArc η t c i + 2*t*u*η (Weyl.α i:K) := by
  fin_cases i <;> exact evaluate η t u c _ _ _ _ _ hu ht

end Shift

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
