import HigherReconstruction.HXRoots
import HigherReconstruction.HXResidual

/-!
# The translated germ is split A₁ already over Frac(K[[t]]) when K contains √−360
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open GenericDoubleRoot Chart Singular
universe u v
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [Field L]
set_option maxRecDepth 4200
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000



open PowerSeries (C X constantCoeff)
variable (c : K)

theorem residual_root (b : K) (hb : b^2 = -360) :
    ∃ r : Generic K, r^2 = (A c-B c)*(A c-D c)*(A c-E c) := by
  have bn : b ≠ 0 := by
    intro e
    rw [e] at hb
    norm_num at hb
  obtain ⟨a,ha⟩ := disk_root (by norm_num) (tailUnit c) b bn (hb.trans (tail_head c).symm)
  refine ⟨ι K ((X : PowerSeries K)^6 * (a : PowerSeries K)),?_⟩
  rw [←map_pow,mul_pow,ha,←pow_mul,punctured]

theorem nonzero_residual : (A c-B c)*(A c-D c)*(A c-E c) ≠ 0 := by
  obtain ⟨ab,ad,ae,_⟩ := roots_distinct c
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ad))
    (sub_ne_zero.mpr ae)

theorem unit_roots (b : K) (hb : b^2 = -360) (σ : Generic K →+* L) :
    ∃ s r : (Disk L)ˣ, (s : Disk L)^2 = Y σ c ∧ (r : Disk L)^2 = R σ c := by
  let a := σ (ι K (b1 C X c))
  have ha : a^2 = σ (A c) := by
    rw [show a = σ (ι K (b1 C X c)) from rfl,←map_pow,←map_pow]
    rfl
  have an : a ≠ 0 := fun e => center_ne σ c (by rw [←ha,e];simp)
  have ha' : a^2 = constantCoeff (Y σ c) := by simp [Y,ha]
  obtain ⟨s,hs⟩ := disk_root (two_ne σ) (Y σ c) a an ha'
  obtain ⟨d,hd⟩ := residual_root c b hb
  have dn : σ d ≠ 0 := by
    apply (map_ne_zero_iff σ σ.injective).mpr
    intro e
    apply nonzero_residual c
    rw [←hd,e];simp
  have hd' : (σ d)^2 = constantCoeff (R σ c) := by
    rw [←map_pow,hd,punctured,constant_residual]
  obtain ⟨r,hr⟩ := disk_root (two_ne σ) (R σ c) _ dn hd'
  exact ⟨s,r,hs,hr⟩

theorem split (b : K) (hb : b^2 = -360) (σ : Generic K →+* L) :
    Nonempty (completeAt (germ σ c) ≃ₐ[L] completeAt (A₁ : Ring3 L)) := by
  obtain ⟨s,r,hs,hr⟩ := unit_roots c b hb σ
  exact split_from_units σ c s r hs hr

#print axioms residual_root
#print axioms split

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

