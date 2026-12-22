import D5GeoKMOverlap

/-! First K–M chart over the original base open D(b). This is not a chart
overlap: the coordinate is recovered as a/b in the original base ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap

open Polynomial (C X)
universe u
variable {R : Type u} [CommRing R]

def originalChartScalar (d : Side R) : R →+* Chart d :=
  (Ideal.Quotient.mk (relations d)).comp C

abbrev BaseAwayB (d : Side R) := Localization.Away d.b
abbrev ChartAwayB (d : Side R) := Localization.Away (originalChartScalar d d.b)

def originalBCoeff (d : Side R) : R →+* ChartAwayB d :=
  (algebraMap (Chart d) (ChartAwayB d)).comp (originalChartScalar d)

def originalBCoord (d : Side R) : ChartAwayB d :=
  algebraMap (Chart d) (ChartAwayB d) (coord d)

def originalBaseB (d : Side R) : R →+* BaseAwayB d := algebraMap R (BaseAwayB d)

private def inverseB (d : Side R) : BaseAwayB d :=
  IsLocalization.Away.invSelf (S:=BaseAwayB d) d.b

def coordinateOverBaseB (d : Side R) : BaseAwayB d :=
  originalBaseB d d.a * inverseB d

private theorem b_mul_inverse (d : Side R) : originalBaseB d d.b * inverseB d = 1 :=
  IsLocalization.Away.mul_invSelf (S:=BaseAwayB d) d.b

private theorem inverse_mul_b (d : Side R) : inverseB d * originalBaseB d d.b = 1 :=
  (mul_comm _ _).trans (b_mul_inverse d)

private theorem coordinate_times_b (d : Side R) :
    coordinateOverBaseB d * originalBaseB d d.b = originalBaseB d d.a := by
  rw [coordinateOverBaseB,mul_assoc,inverse_mul_b,mul_one]

private theorem chart_denominator_unit (d : Side R) : IsUnit (originalBCoeff d d.b) := by
  change IsUnit (algebraMap (Chart d) (ChartAwayB d) (originalChartScalar d d.b))
  exact isUnit_of_mul_eq_one _ _
    (IsLocalization.Away.mul_invSelf (S:=ChartAwayB d) (originalChartScalar d d.b))

def baseAwayBToChart (d : Side R) : BaseAwayB d →+* ChartAwayB d :=
  IsLocalization.Away.lift (S:=BaseAwayB d) (g:=originalBCoeff d) d.b
    (chart_denominator_unit d)

theorem baseAwayBToChart_scalar (d : Side R) (r : R) :
    baseAwayBToChart d (originalBaseB d r) = originalBCoeff d r :=
  IsLocalization.Away.lift_eq (S:=BaseAwayB d) (g:=originalBCoeff d) d.b
    (chart_denominator_unit d) r

private def evaluateB (d : Side R) : Polynomial R →+* BaseAwayB d :=
  Polynomial.eval₂RingHom (originalBaseB d) (coordinateOverBaseB d)

private theorem evalB_C (d : Side R) (r : R) : evaluateB d (C r) = originalBaseB d r := by
  simp only [evaluateB,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]

private theorem evalB_X (d : Side R) : evaluateB d X = coordinateOverBaseB d := by
  simp only [evaluateB,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]

private theorem relationsB (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    relations d ≤ RingHom.ker (evaluateB d) := by
  refine Ideal.span_le.mpr ?_
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · apply RingHom.mem_ker.mpr
    simp only [map_sub,map_mul,evalB_C,evalB_X,coordinate_times_b,sub_self]
  · apply RingHom.mem_ker.mpr
    simp only [map_add,map_mul,evalB_C,evalB_X]
    have h := congrArg (originalBaseB d) det
    rw [map_add,map_mul,map_mul,map_zero] at h
    have hh : inverseB d *
        (originalBaseB d d.a * originalBaseB d d.c +
          originalBaseB d d.b * originalBaseB d d.e) = 0 := by
      rw [h,mul_zero]
    rw [mul_add,← mul_assoc (inverseB d) (originalBaseB d d.a),
      ← mul_assoc (inverseB d) (originalBaseB d d.b),inverse_mul_b,one_mul] at hh
    simpa only [coordinateOverBaseB,mul_comm (originalBaseB d d.a) (inverseB d)] using hh

private def evalChartB (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    Chart d →+* BaseAwayB d :=
  Ideal.Quotient.lift (relations d) (evaluateB d)
    (fun _ h => RingHom.mem_ker.mp (relationsB d det h))

private theorem evalChartB_scalar (d : Side R) (det : d.a*d.c + d.b*d.e = 0) (r : R) :
    evalChartB d det (originalChartScalar d r) = originalBaseB d r := by
  change (Ideal.Quotient.lift (relations d) (evaluateB d) _)
    (Ideal.Quotient.mk (relations d) (C r)) = _
  rw [Ideal.Quotient.lift_mk,evalB_C]

private theorem evalChartB_coord (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    evalChartB d det (coord d) = coordinateOverBaseB d := by
  change (Ideal.Quotient.lift (relations d) (evaluateB d) _)
    (Ideal.Quotient.mk (relations d) X) = _
  rw [Ideal.Quotient.lift_mk,evalB_X]

private theorem evalChartB_unit (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    IsUnit (evalChartB d det (originalChartScalar d d.b)) := by
  rw [evalChartB_scalar]
  exact isUnit_of_mul_eq_one _ _ (b_mul_inverse d)

def chartAwayBToBase (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    ChartAwayB d →+* BaseAwayB d :=
  IsLocalization.Away.lift (S:=ChartAwayB d) (g:=evalChartB d det)
    (originalChartScalar d d.b) (evalChartB_unit d det)

theorem chartAwayBToBase_scalar (d : Side R) (det : d.a*d.c + d.b*d.e = 0) (r : R) :
    chartAwayBToBase d det (originalBCoeff d r) = originalBaseB d r :=
  (IsLocalization.Away.lift_eq (S:=ChartAwayB d) (g:=evalChartB d det)
    (originalChartScalar d d.b) (evalChartB_unit d det) (originalChartScalar d r)).trans
    (evalChartB_scalar d det r)

theorem chartAwayBToBase_coord (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    chartAwayBToBase d det (originalBCoord d) = coordinateOverBaseB d :=
  (IsLocalization.Away.lift_eq (S:=ChartAwayB d) (g:=evalChartB d det)
    (originalChartScalar d d.b) (evalChartB_unit d det) (coord d)).trans (evalChartB_coord d det)

private theorem bChart_relation (d : Side R) :
    originalBCoord d * originalBCoeff d d.b = originalBCoeff d d.a := by
  symm
  apply sub_eq_zero.mp
  let q : Polynomial R →+* Chart d := Ideal.Quotient.mk (relations d)
  let j : Polynomial R →+* ChartAwayB d := (algebraMap (Chart d) (ChartAwayB d)).comp q
  change j (C d.a) - j X * j (C d.b) = 0
  rw [← map_mul,← map_sub]
  change algebraMap (Chart d) (ChartAwayB d) (q (C d.a - X * C d.b)) = 0
  rw [show q (C d.a - X * C d.b) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),map_zero]

theorem chartFromBase_coord (d : Side R) :
    baseAwayBToChart d (coordinateOverBaseB d) = originalBCoord d := by
  apply (chart_denominator_unit d).mul_right_cancel
  have h := congrArg (baseAwayBToChart d) (coordinate_times_b d)
  rw [map_mul,baseAwayBToChart_scalar,baseAwayBToChart_scalar] at h
  exact h.trans (bChart_relation d).symm

private theorem bChart_roundtrip (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    (baseAwayBToChart d).comp (chartAwayBToBase d det) = RingHom.id (ChartAwayB d) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (originalChartScalar d d.b))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change baseAwayBToChart d (chartAwayBToBase d det (originalBCoeff d r)) =
      originalBCoeff d r
    rw [chartAwayBToBase_scalar,baseAwayBToChart_scalar]
  · change baseAwayBToChart d (chartAwayBToBase d det (originalBCoord d)) = originalBCoord d
    rw [chartAwayBToBase_coord,chartFromBase_coord]

private theorem bBase_roundtrip (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    (chartAwayBToBase d det).comp (baseAwayBToChart d) = RingHom.id (BaseAwayB d) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d.b)
  apply RingHom.ext
  intro r
  change chartAwayBToBase d det (baseAwayBToChart d (originalBaseB d r)) = originalBaseB d r
  rw [baseAwayBToChart_scalar,chartAwayBToBase_scalar]

def kmBaseAwayB (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    ChartAwayB d ≃+* BaseAwayB d :=
  RingEquiv.ofHomInv (chartAwayBToBase d det) (baseAwayBToChart d)
    (bChart_roundtrip d det) (bBase_roundtrip d det)

theorem kmBaseAwayB_scalar (d : Side R) (det : d.a*d.c + d.b*d.e = 0) (r : R) :
    kmBaseAwayB d det (originalBCoeff d r) = originalBaseB d r :=
  chartAwayBToBase_scalar d det r

theorem kmBaseAwayB_coord (d : Side R) (det : d.a*d.c + d.b*d.e = 0) :
    kmBaseAwayB d det (originalBCoord d) = coordinateOverBaseB d :=
  chartAwayBToBase_coord d det

#print axioms kmBaseAwayB
#print axioms kmBaseAwayB_scalar
#print axioms kmBaseAwayB_coord
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
