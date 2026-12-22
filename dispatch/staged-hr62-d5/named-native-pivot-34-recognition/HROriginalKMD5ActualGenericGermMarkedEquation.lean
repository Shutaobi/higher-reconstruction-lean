import HigherReconstruction.D5GeoAlignment
import HigherReconstruction.D5GeoTranslated

/-! Recognize exactly the cited translated generic transverse equation
once all original ambient coordinates and the whole formal disk read
as specified. This is the polynomial/series read of the same H_c,
not an identification of the actual localization or its completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular Weyl Chart
open MvPowerSeries (X C)
universe u v
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [Field L]
variable (σ : Generic K →+* L) (c : K)

theorem originalD5TranslatedGerm_eq_from_markedReads
    (f : S K →+* Ring3 L)
    (hAxis : ∀ a : Base K, f (Section.axis a) =
      C (σ (algebraMap (Base K) (Generic K) a)))
    (hx : f (X V.x) = X Chart.Axis.x)
    (hy : f (X V.y) = embed (Y σ c))
    (hz : f (X V.z) = X Chart.Axis.z + C (z₀ σ c)) :
    f (H_c c) = germ σ c := by
  let g : Generic K →+* Ring3 L := (C : L →+* Ring3 L).comp σ
  have ha : f ∘ surfaceArc c = g ∘ genericArc c := by
    funext j
    have h := congrFun (Weyl.on_axis c) j
    change Section.axis (diskArc c j) = surfaceArc c j at h
    change f (surfaceArc c j) = C (σ (algebraMap (Base K) (Generic K) (diskArc c j)))
    rw [← h]
    exact hAxis (diskArc c j)
  have hP : orbitProduct (g ∘ genericArc c) = C (σ (genericP c)) := by
    rw [← generic_product c]
    simp only [orbitProduct, Function.comp_apply, map_prod, RingHom.comp_apply, g]
  have hG : familyG (g ∘ genericArc c) = (G σ c).map C := by
    rw [G, Polynomial.map_map, ← generic_divX c]
    exact (map_G g (genericArc c)).symm
  rw [← surface_H c, map_H, ha, hx, hy, hz, familyH, hP, hG, Polynomial.eval_map]
  rfl

#print axioms originalD5TranslatedGerm_eq_from_markedReads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
