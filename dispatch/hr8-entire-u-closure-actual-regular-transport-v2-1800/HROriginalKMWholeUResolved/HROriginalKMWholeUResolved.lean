import HROriginalKMWholeUClosure
import D5GeoKMUniversalFirstFullWireOldUTransport
import D5GeoKMUniversalFirstFullWireARegular

/-!
# Resolve actual whole-u A-open density through the full reciprocal open

The old chart's localized A is the same first original A on the actual
whole reciprocal chart. Pull multiplication injectivity along that exact
ring equivalence, use the only named A-localization, then invoke the
verified Pu/V descent. No arbitrary regularity witness remains.
-/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWholeUResolved

open HROriginalWholeUClosure

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

theorem actual_V_A_regular :
    Function.Injective
      (fun x : VOpen K => algebraMap (OldUChart K) (VOpen K) (oldUA K) * x) := by
  intro x y hxy
  let E := fullFirstUCutLocalizedEquiv K
  change algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUA K) * x =
    algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUA K) * y at hxy
  apply E.symm.injective
  apply fullFirstU_A_regular K
  have hA :
      E.symm (algebraMap (OldUChart K) (FullFirstOldUReciprocal K) (oldUA K)) =
        fullFirstURawRead K (firstUProdA K) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (fullFirstUCutLocalizedEquiv_A K).symm
  have he := congrArg E.symm hxy
  simpa only [map_mul, hA] using he

theorem actual_VThenA_injective :
    Function.Injective (algebraMap (VOpen K) (VThenAOpen K)) := by
  intro x y hxy
  let a := algebraMap (OldUChart K) (VOpen K) (oldUA K)
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := VThenAOpen K) a hxy
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hn
  | succ n ih =>
    apply ih
    apply actual_V_A_regular K
    simpa only [a, pow_succ', mul_assoc] using hn

theorem actual_wholeU_A_read_injective :
    Function.Injective (algebraMap (OldUChart K) (WholeAOpen K)) :=
  wholeARead_injective K (actual_VThenA_injective K)

theorem actual_wholeU_original_A_open_closure_kernel :
    RingHom.ker ((algebraMap (OldUChart K) (WholeAOpen K)).comp (firstURawToChart K)) =
      firstUProdWireIdeal K :=
  wholeU_original_A_open_closure_kernel K (actual_VThenA_injective K)

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWholeUResolved

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWholeUResolved

#print axioms actual_V_A_regular
#print axioms actual_VThenA_injective
#print axioms actual_wholeU_A_read_injective
#print axioms actual_wholeU_original_A_open_closure_kernel
