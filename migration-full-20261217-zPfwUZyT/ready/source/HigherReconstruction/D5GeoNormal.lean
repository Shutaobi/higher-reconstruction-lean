import HigherReconstruction.D5GeoTranslated
import HigherReconstruction.D5GeoRoots
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Explicit transverse normal form

In local formal coordinates x,u,z the substitution scales x by
r/s, fixes u and replaces z by (r z − z₀ u)/s². Here s² = Y and
r² is the residual cubic of F. Both are units. The multiplier of
the resulting standard A₁ equation is (r/s)².
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

open Chart
open MvPowerSeries (X C)
variable (σ : Generic K →+* L) (c : K)

def A₁ : Ring3 L := X Axis.x ^ 2 + X Axis.u ^ 2 + X Axis.z ^ 2

theorem extract (roots : ∀ y : L, ∃ z : L, z^2 = y) :
    ∃ s r : (Disk L)ˣ, (s : Disk L)^2 = Y σ c ∧ (r : Disk L)^2 = R σ c := by
  obtain ⟨ab,ad,ae,_⟩ := roots_distinct c
  obtain ⟨s,hs⟩ := Lift.linear (two_ne σ) roots _ (center_ne σ c)
  obtain ⟨b,hb⟩ := Lift.shifted (two_ne σ) roots _ _ (σ.injective.ne ab)
  obtain ⟨d,hd⟩ := Lift.shifted (two_ne σ) roots _ _ (σ.injective.ne ad)
  obtain ⟨e,he⟩ := Lift.shifted (two_ne σ) roots _ _ (σ.injective.ne ae)
  refine ⟨s,b*d*e,hs,?_⟩
  simp only [Units.val_mul,mul_pow,hb,hd,he,R,Y]

theorem scaled (a b w r : Disk L) (hy : IsUnit (Y σ c))
    (hp : Y σ c * a^2 = R σ c) (hq : Y σ c * b = r)
    (hw : Y σ c * w = -PowerSeries.C (z₀ σ c)) (hr : r^2 = R σ c) :
    change a b w (germ σ c) = embed a ^ 2 * A₁ := by
  have e := congrArg (change a b w) (germ_square σ c)
  have hc : change a b w (C (z₀ σ c)) = C (z₀ σ c) :=
    AlgHom.commutes (change a b w) _
  simp only [map_add,map_mul,map_pow,change_embed,change_X,triple,hc] at e
  have hz : embed (Y σ c) * (embed b * X Axis.z + embed w * X Axis.u) +
      C (z₀ σ c) * X Axis.u = embed r * X Axis.z := by
    rw [mul_add,← mul_assoc,← mul_assoc (embed (Y σ c)) (embed w),← map_mul,← map_mul,
      hq,hw,map_neg,embed_C,neg_mul,add_assoc,neg_add_cancel,add_zero]
  have hx : embed (Y σ c) * embed a ^ 2 = embed (R σ c) := by
    rw [← map_pow,← map_mul,hp]
  apply (hy.map embed).mul_left_cancel
  rw [e,hz,mul_pow,mul_pow,← mul_assoc,hx,← map_pow,hr,← mul_assoc,hx,A₁]
  ring

omit [CharZero K] in
theorem choose_scalars (s r : (Disk L)ˣ) (hs : (s : Disk L)^2 = Y σ c)
    (hr : (r : Disk L)^2 = R σ c) :
    ∃ a b : (Disk L)ˣ, ∃ w : Disk L,
      Y σ c * (a : Disk L)^2 = R σ c ∧ Y σ c * (b : Disk L) = ↑r ∧
      Y σ c * w = -PowerSeries.C (z₀ σ c) := by
  let y := s^2
  have he : (y : Disk L) = Y σ c := by rw [show y = s^2 from rfl,pow_two,Units.val_mul,← pow_two,hs]
  refine ⟨s⁻¹ * r,y⁻¹ * r,↑y⁻¹ * -PowerSeries.C (z₀ σ c),?_,?_,?_⟩
  · rw [← hs,Units.val_mul,← mul_pow,← mul_assoc,
      show (s : Disk L) * ↑s⁻¹ = 1 from s.val_inv,one_mul,hr]
  · rw [← he,Units.val_mul,← mul_assoc,
      show (y : Disk L) * ↑y⁻¹ = 1 from y.val_inv,one_mul]
  · rw [← he,← mul_assoc,show (y : Disk L) * ↑y⁻¹ = 1 from y.val_inv,one_mul]

theorem geometric_A₁ (roots : ∀ y : L, ∃ z : L, z^2 = y) :
    ∃ (φ : Ring3 L ≃ₐ[L] Ring3 L) (d : Ring3 L),
      IsUnit d ∧ φ (germ σ c) = d * A₁ := by
  obtain ⟨s,r,hs,hr⟩ := extract σ c roots
  obtain ⟨a,b,w,hp,hq,hw⟩ := choose_scalars σ c s r hs hr
  have hy : IsUnit (Y σ c) := hs ▸ s.isUnit.pow 2
  exact ⟨triangular a b w,embed (a : Disk L)^2,(a.isUnit.map embed).pow 2,
    scaled σ c a b w r hy hp hq hw hr⟩

abbrev completeAt (f : Ring3 L) := Ring3 L ⧸ Ideal.span ({f} : Set (Ring3 L))

/-- This is the completed hypersurface ring, not solely a comparison of tangent cones. -/
theorem transverse (roots : ∀ y : L, ∃ z : L, z^2 = y) :
    Nonempty (completeAt (germ σ c) ≃ₐ[L] completeAt (A₁ : Ring3 L)) := by
  obtain ⟨φ,d,hd,hφ⟩ := geometric_A₁ σ c roots
  refine ⟨Ideal.quotientEquivAlg _ _ φ ?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span ({A₁} : Set (Ring3 L)) = Ideal.span ({φ (germ σ c)} : Set (Ring3 L))
  rw [hφ,Ideal.span_singleton_mul_left_unit hd]

end HigherReconstruction.D5Contact.Formal.Geometry
