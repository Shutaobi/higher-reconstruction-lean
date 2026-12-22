import D5NativeKMSixthActualHAffineRatios
import D5NativeKMSixthActualVOpenHUnit

/-! In the actual native characteristic-zero setting, D(P_u) equals
D(P_u H). Indeed after quotienting D(P_u) by H, the formula H=1+V² Ẑ
makes V invertible. This factors through the genuine D(P_u V), where
the original old factor equation proves H invertible, so the quotient
is zero. No domain, saturation, or scheme-closure premise is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem nativeSixth_H_isUnit_on_entire_Pu (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthPrincipalRead c i (nativeUChartH c i)) := by
  let h := nativeSixthPrincipalRead c i (nativeUChartH c i)
  let I : Ideal (NativeSixthPrincipalRing c i) := Ideal.span {h}
  let Q := NativeSixthPrincipalRing c i ⧸ I
  let q : NativeSixthPrincipalRing c i →+* Q := Ideal.Quotient.mk I
  let g : nativeUChartRing c i →+* Q := q.comp (nativeSixthPrincipalRead c i)
  let v := g (nativeUChartRatio c i)
  let z := g (nativeUChartZ c i)
  have hzero : g (nativeUChartH c i) = 0 := by
    change q h = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h))
  have hvrel : 1 + v ^ 2 * z = 0 := by
    simpa only [nativeUChartH, map_add, map_one, map_mul, map_pow] using hzero
  have hv : IsUnit v := isUnit_of_mul_eq_one v (-(v * z)) (by
    calc
      _ = 1 - (1 + v ^ 2 * z) := by ring
      _ = _ := by rw [hvrel, sub_zero])
  have hp : IsUnit (g (nativeUChartProduct c i)) :=
    IsUnit.map q (IsLocalization.Away.algebraMap_isUnit
      (S := NativeSixthPrincipalRing c i) (nativeUChartProduct c i))
  have hpv : IsUnit (g (nativeUChartProduct c i * nativeUChartRatio c i)) := by
    rw [map_mul]
    exact hp.mul hv
  let l : NativeSixthVPrincipalRing c i →+* Q :=
    IsLocalization.Away.lift (S := NativeSixthVPrincipalRing c i) (g := g)
      (nativeUChartProduct c i * nativeUChartRatio c i) hpv
  have hread (a : nativeUChartRing c i) : l (nativeSixthVPrincipalRead c i a) = g a :=
    IsLocalization.Away.lift_eq (S := NativeSixthVPrincipalRing c i) (g := g)
      (nativeUChartProduct c i * nativeUChartRatio c i) hpv a
  have h0 : IsUnit (0 : Q) := by
    have hH := IsUnit.map l (nativeSixthV_H_isUnit c i)
    rw [hread, hzero] at hH
    exact hH
  obtain ⟨uH, huH⟩ := h0
  have h01 : (0 : Q) = 1 := by
    have hu := Units.mul_inv uH
    rw [huH, zero_mul] at hu
    exact hu
  have hone : (1 : NativeSixthPrincipalRing c i) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q 1 = 0
    rw [map_one]
    exact h01.symm
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hone
  exact isUnit_of_mul_eq_one h w hw.symm

private theorem nativeSixth_PuH_unit_on_Pu (c : K) (i : {z : K // z ^ 2 = -1}) :
    IsUnit (nativeSixthPrincipalRead c i (nativeUChartProduct c i * nativeUChartH c i)) := by
  rw [map_mul]
  exact (IsLocalization.Away.algebraMap_isUnit (S := NativeSixthPrincipalRing c i)
    (nativeUChartProduct c i)).mul (nativeSixth_H_isUnit_on_entire_Pu c i)

def nativeSixthPuFromH (c : K) (i : {z : K // z ^ 2 = -1}) :
    NativeSixthHPrincipalRing c i →+* NativeSixthPrincipalRing c i :=
  IsLocalization.Away.lift (S := NativeSixthHPrincipalRing c i) (g := nativeSixthPrincipalRead c i)
    (nativeUChartProduct c i * nativeUChartH c i) (nativeSixth_PuH_unit_on_Pu c i)

theorem nativeSixthPuFromH_read (c : K) (i : {z : K // z ^ 2 = -1}) (a : nativeUChartRing c i) :
    nativeSixthPuFromH c i (nativeSixthHPrincipalRead c i a) = nativeSixthPrincipalRead c i a :=
  IsLocalization.Away.lift_eq (S := NativeSixthHPrincipalRing c i) (g := nativeSixthPrincipalRead c i)
    (nativeUChartProduct c i * nativeUChartH c i) (nativeSixth_PuH_unit_on_Pu c i) a

theorem nativeSixthPuFromH_fromPu (c : K) (i : {z : K // z ^ 2 = -1}) :
    (nativeSixthPuFromH c i).comp (nativeSixthHPrincipalFromPu c i) =
      RingHom.id (NativeSixthPrincipalRing c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (nativeUChartProduct c i))
  apply RingHom.ext
  intro a
  change nativeSixthPuFromH c i (nativeSixthHPrincipalFromPu c i (nativeSixthPrincipalRead c i a)) =
    nativeSixthPrincipalRead c i a
  rw [nativeSixthHPrincipalFromPu_read, nativeSixthPuFromH_read]

theorem nativeSixthFromPu_PuFromH (c : K) (i : {z : K // z ^ 2 = -1}) :
    (nativeSixthHPrincipalFromPu c i).comp (nativeSixthPuFromH c i) =
      RingHom.id (NativeSixthHPrincipalRing c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (nativeUChartProduct c i * nativeUChartH c i))
  apply RingHom.ext
  intro a
  change nativeSixthHPrincipalFromPu c i (nativeSixthPuFromH c i (nativeSixthHPrincipalRead c i a)) =
    nativeSixthHPrincipalRead c i a
  rw [nativeSixthPuFromH_read, nativeSixthHPrincipalFromPu_read]

def nativeSixthPuHEquiv (c : K) (i : {z : K // z ^ 2 = -1}) :
    NativeSixthPrincipalRing c i ≃+* NativeSixthHPrincipalRing c i :=
  RingEquiv.ofRingHom (nativeSixthHPrincipalFromPu c i) (nativeSixthPuFromH c i)
    (nativeSixthFromPu_PuFromH c i) (nativeSixthPuFromH_fromPu c i)

#print axioms nativeSixth_H_isUnit_on_entire_Pu
#print axioms nativeSixthPuFromH_read
#print axioms nativeSixthPuHEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
