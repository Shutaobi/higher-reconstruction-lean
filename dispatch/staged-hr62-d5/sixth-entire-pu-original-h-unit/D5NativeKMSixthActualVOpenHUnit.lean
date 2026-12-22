import D5NativeKMSixthActualHomogeneousPairs

/-! Over D(P_u V), the literal H is a unit: transport the actual old
X'Y' + 2P_v = 0 and the literal homogeneous Cartan product. This uses
characteristic zero and the real native first reciprocal chart maps.
No claim about H on D(P_u) itself is made in this leaf. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

abbrev NativeSixthVPrincipalRing (c : K) (i : {z : K // z ^ 2 = -1}) :=
  Localization.Away (nativeUChartProduct c i * nativeUChartRatio c i)

def nativeSixthVPrincipalRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    nativeUChartRing c i →+* NativeSixthVPrincipalRing c i := algebraMap _ _

private theorem nativeSixthV_P_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthVPrincipalRead c i (nativeUChartProduct c i)) :=
  IsLocalization.Away.isUnit_of_dvd (S := NativeSixthVPrincipalRing c i)
    (nativeUChartProduct c i * nativeUChartRatio c i) ⟨nativeUChartRatio c i, rfl⟩

private theorem nativeSixthV_V_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthVPrincipalRead c i (nativeUChartRatio c i)) :=
  IsLocalization.Away.isUnit_of_dvd (S := NativeSixthVPrincipalRing c i)
    (nativeUChartProduct c i * nativeUChartRatio c i) ⟨nativeUChartProduct c i, mul_comm _ _⟩

def nativeSixthVFromOverlap (c : K) (i : {z : K // z ^ 2 = -1}) :
    Overlap (actual c i).rev →+* NativeSixthVPrincipalRing c i :=
  IsLocalization.Away.lift (S := Overlap (actual c i).rev) (g := nativeSixthVPrincipalRead c i)
    (nativeUChartRatio c i) (nativeSixthV_V_isUnit c i)

theorem nativeSixthVFromOverlap_read (c : K) (i : {z : K // z ^ 2 = -1}) (a : nativeUChartRing c i) :
    nativeSixthVFromOverlap c i (nativeSixthNewOverlapRead c i a) = nativeSixthVPrincipalRead c i a :=
  IsLocalization.Away.lift_eq (S := Overlap (actual c i).rev) (g := nativeSixthVPrincipalRead c i)
    (nativeUChartRatio c i) (nativeSixthV_V_isUnit c i) a

theorem nativeSixthVFromOverlap_gen (c : K) (i : {z : K // z ^ 2 = -1}) :
    nativeSixthVFromOverlap c i (gen (actual c i).rev) =
      nativeSixthVPrincipalRead c i (nativeUChartRatio c i) :=
  nativeSixthVFromOverlap_read c i (nativeUChartRatio c i)

def nativeSixthVOldRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    VChart c i →+* NativeSixthVPrincipalRing c i :=
  (nativeSixthVFromOverlap c i).comp (nativeSixthOldOverlapRead c i)

private theorem nativeSixth_old_product_reciprocal
    (c : K) (i : {z : K // z ^ 2 = -1}) :
    nativeSixthOldOverlapRead c i (headPv c i) * gen (actual c i).rev ^ 5 =
      nativeSixthNewOverlapRead c i (nativeUChartProduct c i) := by
  calc
    _ = ∏ k : Fin 5, nativeSixthNewOverlapRead c i (nativeUChartFactor c i k) := by
      simpa only [headPv, Finset.card_univ, Fintype.card_fin] using
        nativeUChart_tail_reciprocal_clearing c i (Finset.univ : Finset (Fin 5))
    _ = _ := (map_prod (nativeSixthNewOverlapRead c i).toMonoidHom
      (nativeUChartFactor c i) Finset.univ).symm

theorem nativeSixthV_oldPv_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthVOldRead c i (headPv c i)) := by
  have h := congrArg (nativeSixthVFromOverlap c i) (nativeSixth_old_product_reciprocal c i)
  simp only [map_mul, nativeSixthVFromOverlap_read] at h
  apply isUnit_of_mul_isUnit_left (y :=
    nativeSixthVFromOverlap c i (gen (actual c i).rev ^ 5))
  change IsUnit (nativeSixthVFromOverlap c i (nativeSixthOldOverlapRead c i (headPv c i)) *
    nativeSixthVFromOverlap c i (gen (actual c i).rev ^ 5))
  rw [h]
  exact nativeSixthV_P_isUnit c i

variable [CharZero K]

private def nativeSixthVFieldRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    K →+* NativeSixthVPrincipalRing c i :=
  let f : K →+* Local.BaseRing c := (Ideal.Quotient.mk (Local.equation c)).comp MvPowerSeries.C
  (nativeSixthVPrincipalRead c i).comp ((chartCoeff c (actual c i).rev).hom.comp f)

theorem nativeSixthV_oldY_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthVOldRead c i (headYPrime c i)) := by
  let x := nativeSixthVOldRead c i (headXPrime c i)
  let y := nativeSixthVOldRead c i (headYPrime c i)
  let p := nativeSixthVOldRead c i (headPv c i)
  have eqn : x * y + 2 * p = 0 := by
    have h := congrArg (nativeSixthVOldRead c i) (actual_head_factor_equation c i)
    simpa only [map_add, map_mul, map_ofNat, map_zero] using h
  have hxy : x * y = -(2 * p) := by
    calc
      _ = (x * y + 2 * p) - 2 * p := by ring
      _ = _ := by rw [eqn, zero_sub]
  have ht : IsUnit (2 : NativeSixthVPrincipalRing c i) := by
    have h : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using IsUnit.map (nativeSixthVFieldRead c i) h
  have hp : IsUnit p := nativeSixthV_oldPv_isUnit c i
  have hx : IsUnit (x * y) := by
    rw [hxy]
    exact (ht.mul hp).neg
  exact isUnit_of_mul_isUnit_right hx

theorem nativeSixthV_H_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthVPrincipalRead c i (nativeUChartH c i)) := by
  have h := congrArg (nativeSixthVFromOverlap c i) (nativeUChart_headYPrime_reciprocal_clearing c i)
  change nativeSixthVFromOverlap c i
      (nativeSixthOldOverlapRead c i (headYPrime c i) * gen (actual c i).rev ^ 2) =
    nativeSixthVFromOverlap c i (nativeSixthNewOverlapRead c i (nativeUChartH c i)) at h
  rw [map_mul, map_pow, nativeSixthVFromOverlap_gen, nativeSixthVFromOverlap_read] at h
  rw [← h]
  exact (nativeSixthV_oldY_isUnit c i).mul ((nativeSixthV_V_isUnit c i).pow 2)

#print axioms nativeSixthVFromOverlap_read
#print axioms nativeSixthVFromOverlap_gen
#print axioms nativeSixthV_oldPv_isUnit
#print axioms nativeSixthV_oldY_isUnit
#print axioms nativeSixthV_H_isUnit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
