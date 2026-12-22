import HROriginalKMD5ActualGenericGermMarkedEquation
import HigherReconstruction.D5GeoCoordinates

/-! The original moving coordinates relY, relZ agree, after the exact
generic disk scalar, with the centers used by the existing transverse
germ. In particular the three-root product is exactly z₀ = -P/A,
with the sign determined by the original b₂ = -b₁. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular Weyl Chart
open MvPowerSeries (X C)
universe u v
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [Field L]
variable (σ : Generic K →+* L) (c : K)

def originalD5AxisZCoordinate : Base K :=
  b3 PowerSeries.C PowerSeries.X c * b4 PowerSeries.C PowerSeries.X c *
    b5 PowerSeries.C PowerSeries.X c

theorem originalD5AxisZCoordinate_generic :
    σ (algebraMap (Base K) (Generic K) (originalD5AxisZCoordinate c)) = z₀ σ c := by
  let j := algebraMap (Base K) (Generic K)
  have hP : genericP c = -(A c * j (originalD5AxisZCoordinate c)) := by
    change j (b1 PowerSeries.C PowerSeries.X c) * j (b2 PowerSeries.C PowerSeries.X c) *
      j (b3 PowerSeries.C PowerSeries.X c) * j (b4 PowerSeries.C PowerSeries.X c) *
      j (b5 PowerSeries.C PowerSeries.X c) =
      -(j ((b1 PowerSeries.C PowerSeries.X c)^2) * j (originalD5AxisZCoordinate c))
    rw [b2_neg, originalD5AxisZCoordinate]
    simp only [map_neg, map_pow, map_mul]
    ring
  have h : σ (A c) * σ (j (originalD5AxisZCoordinate c)) + σ (genericP c) = 0 := by
    rw [hP, map_neg, map_mul, add_neg_cancel]
  exact mul_left_cancel₀ (center_ne σ c) (add_right_cancel (h.trans (centre_relation σ c).symm))

omit [CharZero K] in
private theorem originalD5AxisYCoordinate_formal :
    Section.axis ((b1 PowerSeries.C PowerSeries.X c)^2) = (b1 C (X V.t) c)^2 := by
  have h : Section.axis (b1 PowerSeries.C PowerSeries.X c) = b1 C (X V.t) c :=
    congrFun (Weyl.on_axis c) (0 : Index)
  rw [map_pow, h]

omit [CharZero K] in
private theorem originalD5AxisZCoordinate_formal :
    Section.axis (originalD5AxisZCoordinate c) =
      b3 C (X V.t) c * b4 C (X V.t) c * b5 C (X V.t) c := by
  have h3 : Section.axis (b3 PowerSeries.C PowerSeries.X c) = b3 C (X V.t) c :=
    congrFun (Weyl.on_axis c) (2 : Index)
  have h4 : Section.axis (b4 PowerSeries.C PowerSeries.X c) = b4 C (X V.t) c :=
    congrFun (Weyl.on_axis c) (3 : Index)
  have h5 : Section.axis (b5 PowerSeries.C PowerSeries.X c) = b5 C (X V.t) c :=
    congrFun (Weyl.on_axis c) (4 : Index)
  rw [originalD5AxisZCoordinate, map_mul, map_mul, h3, h4, h5]

theorem originalD5TranslatedGerm_eq_from_centeredReads
    (f : S K →+* Ring3 L)
    (hAxis : ∀ a : Base K, f (Section.axis a) =
      C (σ (algebraMap (Base K) (Generic K) a)))
    (hx : f (X V.x) = X Chart.Axis.x)
    (hy : f (Section.relY c) = X Chart.Axis.u)
    (hz : f (Section.relZ c) = X Chart.Axis.z) :
    f (H_c c) = germ σ c := by
  have hY0 : f ((b1 C (X V.t) c)^2) = C (σ (A c)) := by
    calc
      _ = f (Section.axis ((b1 PowerSeries.C PowerSeries.X c)^2)) :=
        congrArg f (originalD5AxisYCoordinate_formal c).symm
      _ = _ := hAxis ((b1 PowerSeries.C PowerSeries.X c)^2)
  have hZ0 : f (b3 C (X V.t) c * b4 C (X V.t) c * b5 C (X V.t) c) = C (z₀ σ c) := by
    calc
      _ = f (Section.axis (originalD5AxisZCoordinate c)) :=
        congrArg f (originalD5AxisZCoordinate_formal c).symm
      _ = C (σ (algebraMap (Base K) (Generic K) (originalD5AxisZCoordinate c))) :=
        hAxis (originalD5AxisZCoordinate c)
      _ = _ := congrArg C (originalD5AxisZCoordinate_generic σ c)
  have hyy : f (X V.y) = embed (Y σ c) := by
    have e : f (X V.y) = X Chart.Axis.u + C (σ (A c)) :=
      sub_eq_iff_eq_add.mp (by simpa only [Section.relY, map_sub, hY0] using hy)
    rw [Y, map_add, Chart.embed_C, Chart.embed_X]
    exact e.trans (add_comm _ _)
  have hzz : f (X V.z) = X Chart.Axis.z + C (z₀ σ c) :=
    sub_eq_iff_eq_add.mp (by simpa only [Section.relZ, map_sub, hZ0] using hz)
  exact originalD5TranslatedGerm_eq_from_markedReads σ c f hAxis hx hyy hzz

#print axioms originalD5AxisZCoordinate_generic
#print axioms originalD5TranslatedGerm_eq_from_centeredReads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
