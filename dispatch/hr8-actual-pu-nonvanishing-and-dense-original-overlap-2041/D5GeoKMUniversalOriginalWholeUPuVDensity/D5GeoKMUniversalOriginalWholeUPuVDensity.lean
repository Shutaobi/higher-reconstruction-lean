import D5GeoKMUniversalOriginalWholeUReciprocalPuRegular
import D5GeoKMUniversalOldUReciprocalSixthCover
import D5GeoKMUniversalFirstActualULocalizedWireKernel
import Mathlib.RingTheory.Coprime.Lemmas

/-! The simultaneous old D(V P_u) used by the sixth and the residual
graphs is schematically dense in the actual whole universal old u-wire
chart, not only in an already localized P_u-chart. First prove D(P_u)
injective by comparing the same original D(V), where P_u is regular, and
using their genuine coprime cover. The original wire kernel then agrees
with its restriction to this fixed dense chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem canonical_equal_after_coprime_opens {A : Type u} [CommRing A]
    {p v a b : A} (hcop : IsCoprime p v)
    (hp : algebraMap A (Localization.Away p) a = algebraMap A (Localization.Away p) b)
    (hv : algebraMap A (Localization.Away v) a = algebraMap A (Localization.Away v) b) : a = b := by
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away p) p hp
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away v) v hv
  obtain ⟨s, t, h⟩ := hcop.pow (m := m) (n := n)
  calc
    a = (s * p ^ m + t * v ^ n) * a := by rw [h, one_mul]
    _ = s * (p ^ m * a) + t * (v ^ n * a) := by ring
    _ = s * (p ^ m * b) + t * (v ^ n * b) := by rw [hm, hn]
    _ = (s * p ^ m + t * v ^ n) * b := by ring
    _ = b := by rw [h, one_mul]

private theorem original_Pu_no_torsion_on_cover {A : Type u} [CommRing A] {p v : A}
    [IsDomain (Localization.Away v)] (hcop : IsCoprime p v)
    (hregular : algebraMap A (Localization.Away v) p ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away p)) := by
  intro a b hp
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away p) p hp
  let j := algebraMap A (Localization.Away v)
  have he : j p ^ n * j a = j p ^ n * j b := by
    simpa only [map_mul, map_pow] using congrArg j hn
  have hv : j a = j b := mul_left_cancel₀ (pow_ne_zero n hregular) he
  exact canonical_equal_after_coprime_opens hcop hp hv

variable (K : Type u) [Field K] [CharZero K]

theorem originalWholeUToPu_injective : Function.Injective (oldUPrincipalRead K) := by
  let v := oldUCoeff K (oldUV K)
  let p := oldUCoeff K (oldUPu K)
  have hcop : IsCoprime v p := by
    apply (Ideal.sup_eq_top_iff_isCoprime v p).mp
    rw [← Ideal.span_insert]
    simpa only [RingHom.id_apply] using oldU_original_V_Pu_unitIdeal K (RingHom.id (OldUChart K))
  letI : IsDomain (Localization.Away v) := originalWholeUReciprocal_isDomain K
  have hreg : algebraMap (OldUChart K) (Localization.Away v) p ≠ 0 :=
    originalWholeUReciprocalPu_ne_zero K
  exact original_Pu_no_torsion_on_cover hcop.symm hreg

theorem originalWholeUToPuV_injective : Function.Injective (originalWholeUToPuV K) :=
  (oldUPrincipalVRead_injective K).comp (originalWholeUToPu_injective K)

theorem originalWholeUDensePuV_wire_kernel :
    RingHom.ker ((originalWholeUToPuV K).comp (firstURawToChart K)) = firstUProdWireIdeal K := by
  rw [RingHom.ker_comp_of_injective _ (originalWholeUToPuV_injective K), firstURawToChart_ker]

#print axioms originalWholeUToPu_injective
#print axioms originalWholeUToPuV_injective
#print axioms originalWholeUDensePuV_wire_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
