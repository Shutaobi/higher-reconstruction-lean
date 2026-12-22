import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! An independent algebraic version of preservation of central
vertex indecomposability. Once the actual map of endomorphism rings
has the literal time-scalar kernel, a nonzero idempotent cannot
disappear after reduction. This uses Nakayama on its image, not any
reduced exceptional-fibre argument or independent bundle selection. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A]

theorem actualFiniteIdempotent_zero_of_in_centralScalar
    (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (e : A) (idem : e * e = e) (h : ∃ a : A, e = t • a) : e = 0 := by
  let E : Module.End R A := LinearMap.mulLeft R e
  let N : Submodule R A := LinearMap.range E
  have hfinite : Module.Finite R N :=
    Module.Finite.of_surjective E.rangeRestrict E.rangeRestrict_surjective
  have hfg : N.FG := Module.Finite.iff_fg.mp hfinite
  rcases h with ⟨a, ha⟩
  have inclusion : N ≤ IsLocalRing.maximalIdeal R • N := by
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    have read : E y = t • E (a * y) := by
      calc
        _ = E (E y) := by
          change e * y = e * (e * y)
          rw [← mul_assoc, idem]
        _ = E (t • (a * y)) := by
          apply congrArg E
          change e * y = t • (a * y)
          rw [ha, smul_mul_assoc]
        _ = _ := E.map_smul t _
    have hay : E (a * y) ∈ N := ⟨a * y, rfl⟩
    rw [read]
    exact Submodule.smul_mem_smul ht hay
  obtain ⟨b, hb, hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (IsLocalRing.maximalIdeal R) N hfg inclusion
  have hbunit : IsUnit b := IsLocalRing.notMem_maximalIdeal.mp (by
    intro hm
    have one_mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      simpa only [sub_sub_cancel] using (IsLocalRing.maximalIdeal R).sub_mem hm hb
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_iff_one.mpr one_mem))
  have heN : e ∈ N := ⟨1, by change e * 1 = e; exact mul_one e⟩
  rcases hbunit with ⟨u, hu⟩
  have hzero : (u : R) • e = 0 := hu.symm ▸ hz e heN
  calc
    e = (↑u⁻¹ : R) • ((u : R) • e) := by simp [smul_smul]
    _ = 0 := by rw [hzero, smul_zero]

theorem actualFiniteIdempotent_map_nonzero_of_centralScalar
    {B : Type w} [Ring B] (q : A →+* B)
    (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (kernel : ∀ x : A, q x = 0 ↔ ∃ a : A, x = t • a)
    (e : A) (idem : e * e = e) (hne : e ≠ 0) : q e ≠ 0 := by
  intro h
  exact hne (actualFiniteIdempotent_zero_of_in_centralScalar t ht e idem ((kernel e).mp h))

theorem actualFiniteIdempotent_no_new_orthogonal_split_of_centralScalar
    {B : Type w} [Ring B] (q : A →+* B)
    (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (kernel : ∀ x : A, q x = 0 ↔ ∃ a : A, x = t • a)
    (e : A)
    (centralNoSplit : ∀ f g : B, f + g = q e → f * f = f → g * g = g →
      f * g = 0 → g * f = 0 → f = 0 ∨ g = 0) :
    ∀ f g : A, f + g = e → f * f = f → g * g = g →
      f * g = 0 → g * f = 0 → f = 0 ∨ g = 0 := by
  intro f g join idemF idemG orthFG orthGF
  have h := centralNoSplit (q f) (q g) ((q.map_add f g).symm.trans (congrArg q join))
    ((q.map_mul f f).symm.trans (congrArg q idemF))
    ((q.map_mul g g).symm.trans (congrArg q idemG))
    ((q.map_mul f g).symm.trans ((congrArg q orthFG).trans q.map_zero))
    ((q.map_mul g f).symm.trans ((congrArg q orthGF).trans q.map_zero))
  rcases h with h | h
  · exact Or.inl (actualFiniteIdempotent_zero_of_in_centralScalar t ht f idemF ((kernel f).mp h))
  · exact Or.inr (actualFiniteIdempotent_zero_of_in_centralScalar t ht g idemG ((kernel g).mp h))

#print axioms actualFiniteIdempotent_zero_of_in_centralScalar
#print axioms actualFiniteIdempotent_map_nonzero_of_centralScalar
#print axioms actualFiniteIdempotent_no_new_orthogonal_split_of_centralScalar
end HigherReconstruction.D5ActualAffine
end
