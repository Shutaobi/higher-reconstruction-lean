import D5GeoKMBaseAwayB
import Mathlib.Tactic.Ring

/-! The first chart over the original base open D(c). Eliminate its original
coordinate by interchanging and negating the two defining equations, reusing
the D(b) inverse without changing either the base map or the coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open Polynomial (C X)
universe u
variable {R : Type u} [CommRing R]

private def eliminateViaC (d : Side R) : Side R := ⟨-d.e,d.c,d.b,-d.a⟩

private theorem eliminateViaC_first (d : Side R) :
    C (eliminateViaC d).a - X * C (eliminateViaC d).b =
      -(X * C d.c + C d.e) := by
  change C (-d.e) - X * C d.c = _
  rw [map_neg]
  ring

private theorem eliminateViaC_second (d : Side R) :
    X * C (eliminateViaC d).c + C (eliminateViaC d).e =
      -(C d.a - X * C d.b) := by
  change X * C d.b + C (-d.a) = _
  rw [map_neg]
  ring

private theorem span_negate_swap (f g : Polynomial R) :
    Ideal.span ({-g,-f} : Set (Polynomial R)) = Ideal.span ({f,g} : Set (Polynomial R)) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (Ideal.span ({f,g} : Set (Polynomial R))).neg_mem (Ideal.subset_span (by simp))
    · exact (Ideal.span ({f,g} : Set (Polynomial R))).neg_mem (Ideal.subset_span (by simp))
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have hf : -f ∈ Ideal.span ({-g,-f} : Set (Polynomial R)) :=
        Ideal.subset_span (by simp)
      simpa only [neg_neg] using (Ideal.span ({-g,-f} : Set (Polynomial R))).neg_mem hf
    · have hg : -g ∈ Ideal.span ({-g,-f} : Set (Polynomial R)) :=
        Ideal.subset_span (by simp)
      simpa only [neg_neg] using (Ideal.span ({-g,-f} : Set (Polynomial R))).neg_mem hg

private theorem relations_eliminateViaC (d : Side R) :
    relations (eliminateViaC d) = relations d := by
  unfold relations
  rw [eliminateViaC_first,eliminateViaC_second]
  exact span_negate_swap _ _

private theorem determinant_eliminateViaC (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    (eliminateViaC d).a * (eliminateViaC d).c +
      (eliminateViaC d).b * (eliminateViaC d).e = 0 := by
  change (-d.e) * d.b + d.c * (-d.a) = 0
  calc
    _ = -(d.a*d.c + d.b*d.e) := by ring
    _ = 0 := by rw [det,neg_zero]

abbrev BaseAwayC (d : Side R) := Localization.Away d.c
abbrev ChartAwayC (d : Side R) := Localization.Away (originalChartScalar d d.c)

def originalCCoeff (d : Side R) : R →+* ChartAwayC d :=
  (algebraMap (Chart d) (ChartAwayC d)).comp (originalChartScalar d)

def originalCCoord (d : Side R) : ChartAwayC d :=
  algebraMap (Chart d) (ChartAwayC d) (coord d)

def originalBaseC (d : Side R) : R →+* BaseAwayC d := algebraMap R (BaseAwayC d)

def coordinateOverBaseC (d : Side R) : BaseAwayC d :=
  (-originalBaseC d d.e) * IsLocalization.Away.invSelf (S:=BaseAwayC d) d.c

private abbrev LocChart (I : Ideal (Polynomial R)) (z : R) :=
  Localization.Away ((Ideal.Quotient.mk I) (C z))

private def locChartOfIdealEq {I J : Ideal (Polynomial R)} (h : I = J) (z : R) :
    LocChart I z ≃+* LocChart J z := by
  subst J
  exact RingEquiv.refl _

private theorem locChartOfIdealEq_mk {I J : Ideal (Polynomial R)} (h : I = J)
    (z : R) (p : Polynomial R) :
    locChartOfIdealEq h z
        (algebraMap (Polynomial R ⧸ I) (LocChart I z) ((Ideal.Quotient.mk I) p)) =
      algebraMap (Polynomial R ⧸ J) (LocChart J z) ((Ideal.Quotient.mk J) p) := by
  subst J
  rfl

private def chartCToSwap (d : Side R) : ChartAwayC d ≃+* ChartAwayB (eliminateViaC d) :=
  locChartOfIdealEq (relations_eliminateViaC d).symm d.c

private theorem chartCToSwap_coeff (d : Side R) (r : R) :
    chartCToSwap d (originalCCoeff d r) = originalBCoeff (eliminateViaC d) r :=
  locChartOfIdealEq_mk (relations_eliminateViaC d).symm d.c (C r)

private theorem chartCToSwap_coord (d : Side R) :
    chartCToSwap d (originalCCoord d) = originalBCoord (eliminateViaC d) :=
  locChartOfIdealEq_mk (relations_eliminateViaC d).symm d.c X

def kmBaseAwayC (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    ChartAwayC d ≃+* BaseAwayC d :=
  (chartCToSwap d).trans (kmBaseAwayB (eliminateViaC d) (determinant_eliminateViaC d det))

theorem kmBaseAwayC_scalar (d : Side R) (det : d.a*d.c + d.b*d.e = 0) (r : R) :
    kmBaseAwayC d det (originalCCoeff d r) = originalBaseC d r := by
  change kmBaseAwayB (eliminateViaC d) (determinant_eliminateViaC d det)
    (chartCToSwap d (originalCCoeff d r)) = _
  rw [chartCToSwap_coeff]
  exact kmBaseAwayB_scalar _ _ r

theorem kmBaseAwayC_symm_scalar (d : Side R) (det : d.a*d.c + d.b*d.e = 0) (r : R) :
    (kmBaseAwayC d det).symm (originalBaseC d r) = originalCCoeff d r := by
  rw [← kmBaseAwayC_scalar d det r, RingEquiv.symm_apply_apply]

theorem kmBaseAwayC_coord (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    kmBaseAwayC d det (originalCCoord d) = coordinateOverBaseC d := by
  calc
    _ = kmBaseAwayB (eliminateViaC d) (determinant_eliminateViaC d det)
        (originalBCoord (eliminateViaC d)) := by
      change kmBaseAwayB (eliminateViaC d) (determinant_eliminateViaC d det)
        (chartCToSwap d (originalCCoord d)) = _
      rw [chartCToSwap_coord]
    _ = coordinateOverBaseB (eliminateViaC d) := kmBaseAwayB_coord _ _
    _ = coordinateOverBaseC d := by
      unfold coordinateOverBaseC
      change originalBaseC d (-d.e) * IsLocalization.Away.invSelf (S:=BaseAwayC d) d.c = _
      rw [map_neg]

#print axioms kmBaseAwayC
#print axioms kmBaseAwayC_scalar
#print axioms kmBaseAwayC_symm_scalar
#print axioms kmBaseAwayC_coord
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
