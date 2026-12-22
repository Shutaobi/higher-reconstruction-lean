import D5GeoKMUniversalFirstActualUCutForward
import D5GeoKMUniversalFirstActualVPolynomial
import D5GeoKMUniversalFirstActualOldBNonzero

/-! Actual original v=1 ambient chart. The same A,B,C,D of AC+BD
satisfy A−UB and UC+D. The named old X',Y' in the already verified
universal v-chart give a map preserving all original scalar arrows,
and precisely the monic relation proves the second incidence equation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def firstVProdWireA : FirstUProduct K :=
  firstUProdA K - MvPolynomial.C (oldUV K) * firstUProdB K
def firstVProdWireD : FirstUProduct K :=
  MvPolynomial.C (oldUV K) * firstUProdC K + firstUProdD K
def firstVProdWireIdeal : Ideal (FirstUProduct K) :=
  Ideal.span ({firstVProdWireA K, firstVProdWireD K} : Set (FirstUProduct K))

theorem firstVProd_wire_expansion :
    firstUProdF K = firstVProdWireA K * firstUProdC K + firstUProdB K * firstVProdWireD K := by
  unfold firstUProdF firstVProdWireA firstVProdWireD
  ring

theorem firstVProdF_mem_wire : firstUProdF K ∈ firstVProdWireIdeal K := by
  rw [firstVProd_wire_expansion]
  have ha : firstVProdWireA K ∈ firstVProdWireIdeal K := Ideal.subset_span (by simp)
  have hd : firstVProdWireD K ∈ firstVProdWireIdeal K := Ideal.subset_span (by simp)
  exact (firstVProdWireIdeal K).add_mem ((firstVProdWireIdeal K).mul_mem_right _ ha)
    ((firstVProdWireIdeal K).mul_mem_left _ hd)

abbrev FirstVProductCut := FirstUProduct K ⧸ firstVProdWireIdeal K
def firstVProductCutRead : FirstUProduct K →+* FirstVProductCut K :=
  Ideal.Quotient.mk (firstVProdWireIdeal K)

private def firstVBaseVar : OldUParam → OldVChart K
  | .v => originalOldVU K
  | .z => originalOldVZ K
  | .root j => oldVCoeff K (MvPolynomial.X (some j))

def firstVBaseToOldV : OldUBase K →+* OldVChart K :=
  MvPolynomial.eval₂Hom ((oldVCoeff K).comp MvPolynomial.C) (firstVBaseVar K)

theorem firstVBase_read_U : firstVBaseToOldV K (oldUV K) = originalOldVU K :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem firstVBase_read_Z : firstVBaseToOldV K (oldUZ K) = originalOldVZ K :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem firstVBase_read_root (j : Fin 5) :
    firstVBaseToOldV K (oldURoot K j) = oldVCoeff K (MvPolynomial.X (some j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem originalOldVParamRead_root (k : Fin 5) :
    originalOldVParamRead K (oldURoot K k) = oldVCoeff K (MvPolynomial.X (some k)) :=
  MvPolynomial.eval₂Hom_X' ((oldVCoeff K).comp (MvPolynomial.C : K →+* Cartan K))
    _ (OldUParam.root k)

private theorem firstVBase_read_sigma (n : ℕ) :
    firstVBaseToOldV K (oldUSigma K n) = originalOldVParamRead K (oldUSigma K n) := by
  simp only [oldUSigma, map_sum, map_prod]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.prod_congr rfl
  intro k _
  rw [firstVBase_read_root, originalOldVParamRead_root]

theorem firstVBase_read_G :
    firstVBaseToOldV K (firstVParamG K) = originalOldVG K := by
  simp only [firstVParamG, map_add, map_mul, map_pow, map_sub, firstVBase_read_U, firstVBase_read_Z,
    firstVBase_read_sigma, originalOldVG]

theorem firstVBase_read_Y :
    firstVBaseToOldV K (oldUZ K + oldUV K ^ 2) = oldVY K := by
  rw [map_add, map_pow, firstVBase_read_Z, firstVBase_read_U, originalOldVZ, sub_add_cancel]

theorem firstVBase_read_product :
    firstVBaseToOldV K (firstVParamProduct K) = oldVProduct K := by
  rw [firstVParamProduct, map_prod, Fin.prod_univ_five, oldVProduct, vProduct, headProduct]
  simp only [map_add, firstVBase_read_root, firstVBase_read_U, map_mul, ell, originalOldVU]
  ac_rfl

private theorem firstVBase_read_monic :
    oldVProduct K = originalOldVU K * firstVBaseToOldV K (oldUP K) + firstVBaseToOldV K (oldUQ K) -
      oldVY K * originalOldVG K := by
  have hh := congrArg (firstVBaseToOldV K) (firstVParamProduct_monic K)
  rw [firstVBase_read_product, map_sub, map_add, map_mul, firstVBase_read_U, map_mul,
    firstVBase_read_Y, firstVBase_read_G] at hh
  exact hh

private def firstVRawToOldV_var : Bool → OldVChart K
  | false => originalOldVU K * originalOldVB K + firstVBaseToOldV K (oldUP K)
  | true => originalOldVB K + firstVBaseToOldV K (oldUS K)

def firstVRawToOldV : FirstUProduct K →+* OldVChart K :=
  MvPolynomial.eval₂Hom (firstVBaseToOldV K) (firstVRawToOldV_var K)

theorem firstVRawToOldV_C (b : OldUBase K) :
    firstVRawToOldV K (MvPolynomial.C b) = firstVBaseToOldV K b := MvPolynomial.eval₂Hom_C _ _ _
theorem firstVRawToOldV_X :
    firstVRawToOldV K (firstUProdX K) =
      originalOldVU K * originalOldVB K + firstVBaseToOldV K (oldUP K) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem firstVRawToOldV_Y :
    firstVRawToOldV K (firstUProdY K) = originalOldVB K + firstVBaseToOldV K (oldUS K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem firstVRawToOldV_A :
    firstVRawToOldV K (firstUProdA K) = originalOldVU K * originalOldVB K := by
  rw [firstUProdA, map_sub, firstVRawToOldV_X, firstVRawToOldV_C, add_sub_cancel_right]
theorem firstVRawToOldV_B : firstVRawToOldV K (firstUProdB K) = originalOldVB K := by
  rw [firstUProdB, map_sub, firstVRawToOldV_Y, firstVRawToOldV_C, add_sub_cancel_right]
private theorem firstVRawToOldV_innerC :
    firstVRawToOldV K (firstUProdC K) =
      originalOldVU K * originalOldVB K + 2 * firstVBaseToOldV K (oldUP K) := by
  rw [firstUProdC, map_add, firstVRawToOldV_X, firstVRawToOldV_C]
  ring
private theorem firstVRawToOldV_D :
    firstVRawToOldV K (firstUProdD K) = originalOldVZ K * originalOldVB K + 2 * firstVBaseToOldV K (oldUQ K) := by
  simp only [firstUProdD, map_add, map_mul, map_ofNat, firstVRawToOldV_C, firstVRawToOldV_Y,
    firstVBase_read_Z, oldUQ_original]
  ring

private theorem firstVRawToOldV_wireA : firstVRawToOldV K (firstVProdWireA K) = 0 := by
  rw [firstVProdWireA, map_sub, map_mul, firstVRawToOldV_A, firstVRawToOldV_C, firstVBase_read_U,
    firstVRawToOldV_B, sub_self]

private theorem v_wireD_arithmetic {R : Type u} [CommRing R] (u₀ z₀ p q x g pv : R)
    (h : pv = u₀ * p + q - (z₀ + u₀ ^ 2) * g) :
    u₀ * (u₀ * (x - 2 * g) + 2 * p) + (z₀ * (x - 2 * g) + 2 * q) =
      x * (z₀ + u₀ ^ 2) + 2 * pv := by
  rw [h]
  ring

private theorem originalOldV_Y_eq :
    originalOldVZ K + originalOldVU K ^ 2 = oldVY K := by
  rw [originalOldVZ, sub_add_cancel]

private theorem firstVRawToOldV_wireD : firstVRawToOldV K (firstVProdWireD K) = 0 := by
  rw [firstVProdWireD, map_add, map_mul, firstVRawToOldV_C, firstVBase_read_U, firstVRawToOldV_innerC,
    firstVRawToOldV_D, originalOldVB]
  have hm : oldVProduct K =
      originalOldVU K * firstVBaseToOldV K (oldUP K) + firstVBaseToOldV K (oldUQ K) -
        (originalOldVZ K + originalOldVU K ^ 2) * originalOldVG K := by
    rw [originalOldV_Y_eq]
    exact firstVBase_read_monic K
  rw [v_wireD_arithmetic _ _ _ _ _ _ _ hm, originalOldV_Y_eq]
  have h : oldVX K * oldVY K + oldVCoeff K (2 * vProduct K) = 0 := by
    change oldVMk K (MvPolynomial.X false) * oldVMk K (MvPolynomial.X true) +
      oldVMk K (MvPolynomial.C (2 * vProduct K)) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [map_mul, map_ofNat, oldVProduct] using h

private theorem firstVRawToOldV_kills : firstVProdWireIdeal K ≤ RingHom.ker (firstVRawToOldV K) := by
  apply Ideal.span_le.mpr
  intro z hz
  rcases Set.mem_insert_iff.mp hz with h | h
  · subst z
    exact RingHom.mem_ker.mpr (firstVRawToOldV_wireA K)
  · have hh : z = firstVProdWireD K := Set.mem_singleton_iff.mp h
    subst z
    exact RingHom.mem_ker.mpr (firstVRawToOldV_wireD K)

def firstVProductCutToChart : FirstVProductCut K →+* OldVChart K :=
  Ideal.Quotient.lift (firstVProdWireIdeal K) (firstVRawToOldV K)
    (fun _ h => RingHom.mem_ker.mp (firstVRawToOldV_kills K h))

theorem firstVProductCutToChart_read (a : FirstUProduct K) :
    firstVProductCutToChart K (firstVProductCutRead K a) = firstVRawToOldV K a :=
  Ideal.Quotient.lift_mk _ _ _

#print axioms firstVProdF_mem_wire
#print axioms firstVBase_read_product
#print axioms firstVBase_read_G
#print axioms firstVRawToOldV_B
#print axioms firstVProductCutToChart_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
