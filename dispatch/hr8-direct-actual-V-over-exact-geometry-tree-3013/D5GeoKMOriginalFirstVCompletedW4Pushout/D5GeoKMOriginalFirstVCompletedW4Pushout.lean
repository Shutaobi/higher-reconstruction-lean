import D5GeoKMOriginalFirstVCompletedNativeReads

/-! The two independently constructed old V specialization arrows
are literally the same ring map. This identifies the exact native
VChart with the completion pushout using original w4OldNative, not
only a fresh abstract isomorphism of chart rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal W4NativeSpecialization HROriginalWireBase
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private theorem originalOldVNativeCompletedRead_via_cut (v : OldVChart K) (a : FirstVProductCut K)
    (ha : oldVChartToFirstVCut K v = a) :
    originalOldVNativeCompletedRead c i v = originalVCompletedOnCut c i a := by
  change (actualFirstVCutEquiv K).symm v = a at ha
  have he : v = actualFirstVCutEquiv K a := (RingEquiv.symm_apply_eq _).1 ha
  change originalOldVNativeCompletedRead c i v =
    originalOldVNativeCompletedRead c i (actualFirstVCutEquiv K a)
  rw [he]

private theorem originalOldVCompleted_coeffs :
    (originalOldVNativeCompletedRead c i).comp (oldVCoeff K) =
      (w4OldNative c i).comp (oldVCoeff K) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    have ht := oldVChartToFirstVCut_C K (MvPolynomial.C k)
    rw [firstVCutCartanRead_C] at ht
    change originalOldVNativeCompletedRead c i (oldVCoeff K (MvPolynomial.C k)) =
      w4OldNative c i (oldVCoeff K (MvPolynomial.C k))
    rw [originalOldVNativeCompletedRead_via_cut c i _ _ ht, originalVCompletedOnCut_k,
      w4OldNative_C, w4CartanNative, MvPolynomial.eval₂Hom_C]
    rfl
  · intro j
    cases j with
    | none =>
      have ht := oldVChartToFirstVCut_C K (MvPolynomial.X none)
      rw [firstVCutCartanRead_U] at ht
      change originalOldVNativeCompletedRead c i (oldVCoeff K (MvPolynomial.X none)) =
        w4OldNative c i (oldVCoeff K (MvPolynomial.X none))
      rw [originalOldVNativeCompletedRead_via_cut c i _ _ ht, originalVCompletedOnCut_U,
        w4OldNative_C, w4CartanNative, MvPolynomial.eval₂Hom_X']
      rfl
    | some k =>
      have ht := oldVChartToFirstVCut_C K (MvPolynomial.X (some k))
      rw [firstVCutCartanRead_root] at ht
      change originalOldVNativeCompletedRead c i (oldVCoeff K (MvPolynomial.X (some k))) =
        w4OldNative c i (oldVCoeff K (MvPolynomial.X (some k)))
      rw [originalOldVNativeCompletedRead_via_cut c i _ _ ht, originalVCompletedOnCut_root,
        w4OldNative_C, w4CartanNative, MvPolynomial.eval₂Hom_X']
      rfl

theorem originalOldVNativeCompletedRead_eq_w4OldNative :
    originalOldVNativeCompletedRead c i = w4OldNative c i := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun (originalOldVCompleted_coeffs c i) a
  · intro j
    cases j
    · change originalOldVNativeCompletedRead c i (oldVX K) = w4OldNative c i (oldVX K)
      rw [originalOldVNativeCompletedRead_via_cut c i _ _ (oldVChartToFirstVCut_X K),
        originalVCompletedOnCut_XPrime, w4OldNative_X]
    · change originalOldVNativeCompletedRead c i (oldVY K) = w4OldNative c i (oldVY K)
      rw [originalOldVNativeCompletedRead_via_cut c i _ _ (oldVChartToFirstVCut_Y K),
        originalVCompletedOnCut_YPrime, w4OldNative_Y]

theorem originalOldV_w4Native_isPushout :
    IsPushout (CommRingCat.ofHom (originalOldVSurfaceArrow (K := K)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (w4OldNative c i)) (CommRingCat.ofHom (vChartScalar c i)) := by
  rw [← originalOldVNativeCompletedRead_eq_w4OldNative c i]
  exact originalOldVNativeCompleted_isPushout c i

#print axioms originalOldVNativeCompletedRead_eq_w4OldNative
#print axioms originalOldV_w4Native_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
