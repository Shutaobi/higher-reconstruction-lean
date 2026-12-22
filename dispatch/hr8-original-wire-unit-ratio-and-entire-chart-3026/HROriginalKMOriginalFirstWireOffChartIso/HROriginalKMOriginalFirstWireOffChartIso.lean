import HROriginalKMOriginalFirstWireOffRatio

/-! At either actual unit the one-variable chart is the base, not
merely an injective dense image. The inverse reads all original
coefficients identically and the ratio is forced by the original
relations. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.HROriginalFirstWireOffChartIso

open WireSideBaseChange HROriginalFirstWireOffRatio
universe u
variable {R : Type u} [CommRing R]
variable (d : Side R) (z : R)

private def wireSideEval (hA : d.a - z * d.b = 0) (hD : z * d.c + d.e = 0) : Chart d →+* R :=
  sideLift d (RingHom.id R) z hA hD

private def wireSideIso (hA : d.a - z * d.b = 0) (hD : z * d.c + d.e = 0)
    (hz : sideBase d z = coord d) : Chart d ≃+* R :=
  RingEquiv.ofRingHom (wireSideEval d z hA hD) (sideBase d)
    (RingHom.ext (sideLift_C d (RingHom.id R) z hA hD))
    (side_hom_ext d ((sideBase d).comp (wireSideEval d z hA hD)) (RingHom.id (Chart d))
      (fun a => congrArg (sideBase d) (sideLift_C d (RingHom.id R) z hA hD a))
      ((congrArg (sideBase d) (sideLift_X d (RingHom.id R) z hA hD)).trans hz))

private theorem wireSideIso_coeff (hA : d.a - z * d.b = 0) (hD : z * d.c + d.e = 0)
    (hz : sideBase d z = coord d) :
    (wireSideIso d z hA hD hz).toRingHom.comp (sideBase d) = RingHom.id R :=
  RingHom.ext (sideLift_C d (RingHom.id R) z hA hD)

private theorem sideRatioAtB_coord (hb : d.b * z = 1) :
    sideBase d (sideRatioAtB d z) = coord d := by
  have hi : sideBase d d.b * sideBase d z = 1 := by rw [← map_mul, hb, map_one]
  apply wireRightCancelOfInverse hi
  calc
    _ = sideBase d (sideRatioAtB d z * d.b) := (map_mul _ _ _).symm
    _ = sideBase d d.a := congrArg (sideBase d) (sub_eq_zero.mp (sideRatioAtB_A d z hb)).symm
    _ = _ := sub_eq_zero.mp (chart_side_relA d)

private theorem sideRatioAtC_coord (hc : d.c * z = 1) :
    sideBase d (sideRatioAtC d z) = coord d := by
  have hi : sideBase d d.c * sideBase d z = 1 := by rw [← map_mul, hc, map_one]
  apply wireRightCancelOfInverse hi
  have he : sideBase d (sideRatioAtC d z) * sideBase d d.c + sideBase d d.e = 0 := by
    rw [← map_mul, ← map_add, sideRatioAtC_D d z hc, map_zero]
  exact add_right_cancel (he.trans (chart_side_relD d).symm)

def sideChartIsoAtUnitB (hb : d.b * z = 1) (h : d.a * d.c + d.b * d.e = 0) : Chart d ≃+* R :=
  wireSideIso d (sideRatioAtB d z) (sideRatioAtB_A d z hb) (sideRatioAtB_D d z hb h)
    (sideRatioAtB_coord d z hb)

def sideChartIsoAtUnitC (hc : d.c * z = 1) (h : d.a * d.c + d.b * d.e = 0) : Chart d ≃+* R :=
  wireSideIso d (sideRatioAtC d z) (sideRatioAtC_A d z hc h) (sideRatioAtC_D d z hc)
    (sideRatioAtC_coord d z hc)

theorem sideChartIsoAtUnitB_coeff (hb : d.b * z = 1) (h : d.a * d.c + d.b * d.e = 0) :
    (sideChartIsoAtUnitB d z hb h).toRingHom.comp (sideBase d) = RingHom.id R :=
  wireSideIso_coeff d (sideRatioAtB d z) _ _ _

theorem sideChartIsoAtUnitC_coeff (hc : d.c * z = 1) (h : d.a * d.c + d.b * d.e = 0) :
    (sideChartIsoAtUnitC d z hc h).toRingHom.comp (sideBase d) = RingHom.id R :=
  wireSideIso_coeff d (sideRatioAtC d z) _ _ _

#print axioms sideChartIsoAtUnitB
#print axioms sideChartIsoAtUnitC
#print axioms sideChartIsoAtUnitB_coeff
#print axioms sideChartIsoAtUnitC_coeff

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.HROriginalFirstWireOffChartIso
