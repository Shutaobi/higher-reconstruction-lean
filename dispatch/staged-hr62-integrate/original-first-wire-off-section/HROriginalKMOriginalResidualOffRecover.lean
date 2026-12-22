import D5GeoKMUniversalResidualOldMap

/-! Local reconstruction of the two residual ratio coordinates over
the open where the actual coefficient multiplying each ratio is a
unit. The exact sign -2 is in the first coefficient, and remains in
both the old equation and the recovered ratio. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffRecover

open W4Universal
universe u
section Generic

variable {S : Type u} [CommRing S]

theorem recoverPivotMul
    (a b e x y u v : S) (ha : a * u = 1) (hb : b * v = 1)
    (h : x * y = a * e * b) :
    (x * u) * (y * v) = e := by
  calc
    _ = (x * y) * (u * v) := by ac_rfl
    _ = (a * e * b) * (u * v) := by rw [h]
    _ = e * (a * u) * (b * v) := by ac_rfl
    _ = e := by rw [ha, hb, mul_one, mul_one]

theorem recoverPivotFirst (a x u : S) (ha : a * u = 1) : a * (x * u) = x := by
  calc
    _ = x * (a * u) := by ac_rfl
    _ = x := by rw [ha, mul_one]

theorem recoverPivotSecond (b y v : S) (hb : b * v = 1) : (y * v) * b = y := by
  calc
    _ = y * (b * v) := by ac_rfl
    _ = y := by rw [hb, mul_one]

end Generic

variable (K : Type u) [Field K]

def offPivotAlpha (r : Fin 5) : OldVChart K := -(2 * oldVCoeff K (prefixAt K r))
def offPivotBeta (r : Fin 5) : OldVChart K := oldVCoeff K (suffixAt K r)
def offPivotMiddle (r : Fin 5) : OldVChart K := oldVCoeff K (ell K r)

theorem oldVActualXYRelation : oldVX K * oldVY K + oldVCoeff K (2 * vProduct K) = 0 := by
  change oldVMk K (MvPolynomial.X false) * oldVMk K (MvPolynomial.X true) +
    oldVMk K (MvPolynomial.C (2 * vProduct K)) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem oldVActualXY_factor_at (r : Fin 5) :
    oldVX K * oldVY K = offPivotAlpha K r * offPivotMiddle K r * offPivotBeta K r := by
  have hf : oldVCoeff K (2 * vProduct K) =
      2 * oldVCoeff K (prefixAt K r) * oldVCoeff K (ell K r) * oldVCoeff K (suffixAt K r) := by
    rw [← pivot_cartan_full K r]
    simp only [map_mul, map_ofNat, mul_assoc]
  calc
    _ = oldVX K * oldVY K + oldVCoeff K (2 * vProduct K) - oldVCoeff K (2 * vProduct K) := by
      rw [add_sub_cancel_right]
    _ = -(oldVCoeff K (2 * vProduct K)) := by rw [oldVActualXYRelation, zero_sub]
    _ = _ := by rw [hf, offPivotAlpha, offPivotMiddle, offPivotBeta, neg_mul, neg_mul]

theorem offPivotAlpha_reads (r : Fin 5) :
    oldToResidual K r (offPivotAlpha K r) = -(2 * eAtCoeff K r (prefixAt K r)) := by
  rw [offPivotAlpha, map_neg, map_mul, map_ofNat, oldToResidual_C]

theorem offPivotBeta_reads (r : Fin 5) :
    oldToResidual K r (offPivotBeta K r) = eAtCoeff K r (suffixAt K r) :=
  oldToResidual_C K r _

theorem offPivotX_reads (r : Fin 5) :
    oldToResidual K r (oldVX K) = oldToResidual K r (offPivotAlpha K r) * pAt K r := by
  rw [oldToResidual_X, oldXAt, offPivotAlpha_reads, neg_mul]

theorem offPivotY_reads (r : Fin 5) :
    oldToResidual K r (oldVY K) = qAt K r * oldToResidual K r (offPivotBeta K r) := by
  rw [oldToResidual_Y, oldYAt, offPivotBeta_reads]

#print axioms recoverPivotMul
#print axioms recoverPivotFirst
#print axioms recoverPivotSecond
#print axioms oldVActualXY_factor_at
#print axioms offPivotX_reads
#print axioms offPivotY_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffRecover
