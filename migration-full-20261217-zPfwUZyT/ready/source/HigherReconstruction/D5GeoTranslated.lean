import HigherReconstruction.D5GeoCoordinates

/-!
# The actual formal germ at the geometric generic singular point

The translated equation retains the original divX polynomial G.
We centre y, z and prove the completed-square identity as an
equality in the three-variable formal power series ring.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

open Chart
open MvPowerSeries (X C)
variable (σ : Generic K →+* L) (c : K)

def Y : Disk L := PowerSeries.C (σ (A c)) + PowerSeries.X

def R : Disk L := (Y σ c - PowerSeries.C (σ (B c))) *
  (Y σ c - PowerSeries.C (σ (D c))) * (Y σ c - PowerSeries.C (σ (E c)))

def z₀ : L := -σ (genericP c) / σ (A c)

omit [CharZero K] in
theorem centre_relation : σ (A c) * z₀ σ c + σ (genericP c) = 0 := by
  rw [z₀,mul_div_cancel₀ _ (center_ne σ c),neg_add_cancel]

def germ : Ring3 L :=
  (X Axis.x)^2 + embed (Y σ c) * (X Axis.z + C (z₀ σ c))^2 +
  2 * C (σ (genericP c)) * (X Axis.z + C (z₀ σ c)) +
  (G σ c).eval₂ C (embed (Y σ c))

theorem eval_formal :
    embed (Y σ c) * (G σ c).eval₂ C (embed (Y σ c)) - C (σ (genericP c))^2 =
      (X Axis.u)^2 * embed (R σ c) := by
  have h := polynomial_identity σ c
  rw [image_shape,GenericDoubleRoot.shape] at h
  have e := congrArg (Polynomial.eval₂ (C : L →+* Ring3 L) (embed (Y σ c))) h
  simp only [Polynomial.eval₂_mul,Polynomial.eval₂_sub,Polynomial.eval₂_X,
    Polynomial.eval₂_C,Polynomial.eval₂_pow,map_neg,map_pow,← sub_eq_add_neg] at e
  rw [e,R]
  simp only [Y,map_mul,map_sub,map_add,embed_X,embed_C,add_sub_cancel_left,mul_assoc]

omit [CharZero K] in
theorem translate :
    embed (Y σ c) * C (z₀ σ c) + C (σ (genericP c)) =
      C (z₀ σ c) * X Axis.u := by
  have h := congrArg (C : L →+* Ring3 L) (centre_relation σ c)
  rw [map_add,map_mul,map_zero] at h
  rw [Y,map_add,embed_C,embed_X,add_mul,add_right_comm,h,zero_add,mul_comm]

theorem germ_square :
    embed (Y σ c) * germ σ c =
    embed (Y σ c) * (X Axis.x)^2 +
      (embed (Y σ c) * X Axis.z + C (z₀ σ c) * X Axis.u)^2 +
      (X Axis.u)^2 * embed (R σ c) := by
  rw [germ, ← translate, ← eval_formal]
  ring

end HigherReconstruction.D5Contact.Formal.Geometry
