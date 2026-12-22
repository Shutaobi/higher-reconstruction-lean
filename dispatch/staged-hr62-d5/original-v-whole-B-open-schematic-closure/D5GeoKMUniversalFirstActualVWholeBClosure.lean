import D5GeoKMUniversalFirstActualVCutEquiv
import D5GeoKMUniversalFirstActualVWholeBOpen

/-! Recover the entire original first v=1 graph cut, not just a further
Cartan-product open. The literal first ambient's D(B) evaluation has
the same kernel as its surjection onto OldVChart. The input about the
old graph on D(B) itself is separate and has an exact two-equation
ideal comparison; no nonflat pullback of a schematic closure is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K]

theorem firstVRawToChart_ker :
    RingHom.ker (firstVRawToOldV K) = firstVProdWireIdeal K := by
  ext a
  simp only [RingHom.mem_ker]
  constructor
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (actualFirstVCutEquiv K).injective
    rw [map_zero]
    change firstVProductCutToChart K (firstVProductCutRead K a) = 0
    rwa [firstVProductCutToChart_read]
  · intro h
    have hh : firstVProductCutRead K a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [← firstVProductCutToChart_read, hh, map_zero]

theorem firstVRawToChart_surjective : Function.Surjective (firstVRawToOldV K) := by
  intro x
  obtain ⟨z, hz⟩ := (actualFirstVCutEquiv K).surjective x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨a, ?_⟩
  change firstVProductCutRead K a = z at ha
  rw [← firstVProductCutToChart_read, ha]
  exact hz

def firstVWholeBDenseRead : FirstUProduct K →+* OldVPrincipalB K :=
  (oldVPrincipalBRead K).comp (firstVRawToOldV K)

variable [CharZero K]

private theorem firstVWholeBDense_ker_to_actual :
    RingHom.ker (firstVWholeBDenseRead K) = RingHom.ker (firstVRawToOldV K) := by
  ext a
  simp only [RingHom.mem_ker, firstVWholeBDenseRead, RingHom.comp_apply]
  constructor
  · intro h
    apply originalWholeOldV_B_open_injective K
    rwa [map_zero]
  · intro h
    rw [h, map_zero]

theorem firstVWholeBDense_ker :
    RingHom.ker (firstVWholeBDenseRead K) = firstVProdWireIdeal K :=
  (firstVWholeBDense_ker_to_actual K).trans (firstVRawToChart_ker K)

private theorem firstVWholeBDense_kills (a : FirstUProduct K)
    (ha : a ∈ RingHom.ker (firstVWholeBDenseRead K)) : firstVRawToOldV K a = 0 := by
  rw [firstVWholeBDense_ker_to_actual] at ha
  exact RingHom.mem_ker.mp ha

abbrev FirstVWholeBClosure := FirstUProduct K ⧸ RingHom.ker (firstVWholeBDenseRead K)

def firstVWholeBClosureRead : FirstVWholeBClosure K →+* OldVChart K :=
  Ideal.Quotient.lift (RingHom.ker (firstVWholeBDenseRead K)) (firstVRawToOldV K)
    (firstVWholeBDense_kills K)

theorem firstVWholeBClosureRead_mk (x : FirstUProduct K) :
    firstVWholeBClosureRead K (Ideal.Quotient.mk _ x) = firstVRawToOldV K x :=
  Ideal.Quotient.lift_mk _ _ _

private theorem firstVWholeBClosureRead_injective : Function.Injective (firstVWholeBClosureRead K) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [firstVWholeBDense_ker_to_actual]
  apply RingHom.mem_ker.mpr
  simp only [firstVWholeBClosureRead_mk] at hxy
  rw [map_sub, hxy, sub_self]

private theorem firstVWholeBClosureRead_surjective : Function.Surjective (firstVWholeBClosureRead K) := by
  intro z
  obtain ⟨a, ha⟩ := firstVRawToChart_surjective K z
  exact ⟨Ideal.Quotient.mk _ a, (firstVWholeBClosureRead_mk K a).trans ha⟩

/-- The closure quotient keeps the literal original ambient read, and
does not remove the locus P_v=0 or U=0. -/
def firstVWholeBClosureEquiv : FirstVWholeBClosure K ≃+* OldVChart K :=
  RingEquiv.ofBijective (firstVWholeBClosureRead K)
    ⟨firstVWholeBClosureRead_injective K, firstVWholeBClosureRead_surjective K⟩

#print axioms firstVRawToChart_ker
#print axioms firstVRawToChart_surjective
#print axioms firstVWholeBDense_ker
#print axioms firstVWholeBClosureRead_mk
#print axioms firstVWholeBClosureEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
