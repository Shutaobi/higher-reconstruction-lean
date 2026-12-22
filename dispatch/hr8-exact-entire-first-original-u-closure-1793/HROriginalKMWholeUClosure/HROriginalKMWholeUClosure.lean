import D5GeoKMUniversalFirstActualULocalizedWireKernel
import D5GeoKMUniversalOldUReciprocalSixthCover
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Whole original u wire closure from the true reciprocal and sixth opens

The original V and Pu form the unit ideal. The actual A-dense map is already
injective on D(Pu); on D(V) it will use the full reciprocal comparison with
the whole v-wire D(B) density. We prove the global algebraic descent of this
injectivity, then the literal original whole-u graph-kernel statement.
-/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWholeUClosure

universe u v

noncomputable section

private theorem equal_after_two_coprime_opens
    {R : Type v} [CommRing R] {s t x y : R} (hst : IsCoprime s t)
    (hs : algebraMap R (Localization.Away s) x = algebraMap R (Localization.Away s) y)
    (ht : algebraMap R (Localization.Away t) x = algebraMap R (Localization.Away t) y) :
    x = y := by
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away s) s hs
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away t) t ht
  obtain ⟨a, b, he⟩ := hst.pow (m := m) (n := n)
  calc
    x = (a * s ^ m + b * t ^ n) * x := by rw [he, one_mul]
    _ = a * (s ^ m * x) + b * (t ^ n * x) := by ring
    _ = a * (s ^ m * y) + b * (t ^ n * y) := by rw [hm, hn]
    _ = (a * s ^ m + b * t ^ n) * y := by ring
    _ = y := by rw [he, one_mul]

private theorem equality_on_open_of_A_torsion
    {R : Type v} [CommRing R] (a s : R)
    (hInj : Function.Injective
      (algebraMap (Localization.Away s)
        (Localization.Away (algebraMap R (Localization.Away s) a))))
    {x y : R} {n : ℕ} (h : a ^ n * x = a ^ n * y) :
    algebraMap R (Localization.Away s) x = algebraMap R (Localization.Away s) y := by
  let S := Localization.Away s
  let ι : R →+* S := algebraMap R S
  let T := Localization.Away (ι a)
  let π : S →+* T := algebraMap S T
  have hUnit : IsUnit (π (ι a)) := IsLocalization.Away.algebraMap_isUnit (S := T) (ι a)
  apply hInj
  change π (ι x) = π (ι y)
  apply (hUnit.pow n).mul_left_cancel
  simpa only [RingHom.comp_apply, map_mul, map_pow] using congrArg (π.comp ι) h

variable (K : Type u) [Field K] [CharZero K]

abbrev VOpen := Localization.Away (oldUCoeff K (oldUV K))
abbrev WholeAOpen := Localization.Away (oldUA K)
abbrev VThenAOpen := Localization.Away (algebraMap (OldUChart K) (VOpen K) (oldUA K))

/-- The first u wire map to its actual A-open is injective. The only still
needed local input in this constructor is that same A-open after inverting
V, not at a narrower Pu·V locus. -/
theorem wholeARead_injective
    (hV : Function.Injective (algebraMap (VOpen K) (VThenAOpen K))) :
    Function.Injective (algebraMap (OldUChart K) (WholeAOpen K)) := by
  intro x y hxy
  let v := oldUCoeff K (oldUV K)
  let pu := oldUCoeff K (oldUPu K)
  have hcop : IsCoprime v pu := by
    apply (Ideal.sup_eq_top_iff_isCoprime v pu).mp
    rw [← Ideal.span_insert]
    simpa only [RingHom.id_apply] using oldU_original_V_Pu_unitIdeal K (RingHom.id (OldUChart K))
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := WholeAOpen K) (oldUA K) hxy
  exact equal_after_two_coprime_opens hcop
    (equality_on_open_of_A_torsion (oldUA K) v hV hn)
    (equality_on_open_of_A_torsion (oldUA K) pu (oldUPrincipalARead_injective K) hn)

theorem wholeU_original_A_open_closure_kernel
    (hV : Function.Injective (algebraMap (VOpen K) (VThenAOpen K))) :
    RingHom.ker ((algebraMap (OldUChart K) (WholeAOpen K)).comp (firstURawToChart K)) =
      firstUProdWireIdeal K := by
  rw [← firstURawToChart_ker]
  ext a
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h
    apply wholeARead_injective K hV
    rwa [map_zero]
  · intro h
    rw [h, map_zero]

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWholeUClosure

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWholeUClosure

#print axioms wholeARead_injective
#print axioms wholeU_original_A_open_closure_kernel
