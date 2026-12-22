import HigherReconstruction.D5GeoRowRegular
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
Nakayama over the actual power-series ring. Applied separately
on the right and on the left it detects units in a noncommutative
finite algebra even if its central parameter is a zero divisor.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K : Type u} [Field K]

open ResidueDual ResidueDual.Series PowerSeries

theorem cover {M : Type u} [AddCommGroup M] [Module (O K) M] [Module.Finite (O K) M]
    (N : Submodule (O K) M) (h : ∀ x : M, ∃ y : M, x-(X : O K) • y ∈ N) :
    ∀ x : M, x ∈ N := by
  let I := Ideal.span {(X : O K)}
  let L := (⊤ : Submodule (O K) (M ⧸ N))
  have le : L ≤ I • L := by
    intro x _
    obtain ⟨a,rfl⟩ := N.mkQ_surjective x
    obtain ⟨y,hy⟩ := h a
    have e : N.mkQ a = (X : O K) • N.mkQ y := by
      rw [← map_smul,← sub_eq_zero,← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [e]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,hh⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    I L Module.Finite.fg_top le
  have hd : X ∣ r := Ideal.mem_span_singleton.mp hr
  have hu : IsUnit (1-r) := unit_of_nonzero _ (by
    rw [coeff_zero_eq_constantCoeff_apply,map_sub,map_one,X_dvd_iff.mp hd,sub_zero]
    exact one_ne_zero)
  intro a
  have hz : N.mkQ a=0 := by
    apply hu.smul_bijective.1
    change (1-r) • N.mkQ a=(1-r) • (0:M ⧸ N)
    rw [sub_smul,one_smul,hh _ Submodule.mem_top,sub_self,smul_zero]
  exact (Submodule.Quotient.mk_eq_zero N).mp hz

theorem unit_of_special {R S : Type u} [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Algebra (O K) R] [Module.Finite (O K) R] (f : R →ₐ[K] S) (onto : Function.Surjective f)
    (ker : ∀ x, f x=0 ↔ ∃ y, (X:O K) • y=x) (a : R) (hu : IsUnit (f a)) :
    IsUnit a := by
  obtain ⟨b,hb,hb'⟩ := isUnit_iff_exists.mp hu
  obtain ⟨z,rfl⟩ := onto b
  apply isUnit_iff_exists_and_exists.mpr
  constructor
  · apply cover (LinearMap.range (LinearMap.mulLeft (O K) a)) _ 1
    intro x
    obtain ⟨y,hy⟩ := (ker (x-a*(z*x))).mp (by
      rw [map_sub,map_mul,map_mul,← mul_assoc,hb,one_mul,sub_self])
    exact ⟨y,z*x,by rw [hy,sub_sub_cancel]; rfl⟩
  · apply cover (LinearMap.range (LinearMap.mulRight (O K) a)) _ 1
    intro x
    obtain ⟨y,hy⟩ := (ker (x-x*z*a)).mp (by
      rw [map_sub,map_mul,map_mul,mul_assoc,hb',mul_one,sub_self])
    exact ⟨y,x*z,by rw [hy,sub_sub_cancel]; rfl⟩

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
