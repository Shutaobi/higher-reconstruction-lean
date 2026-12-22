import D5GeoKMUniversalFirstActualUCutForward
import Mathlib.Algebra.Polynomial.Monomial

/-! The original two incidence equations on the first u chart and the
eliminated old C_u define exactly the same affine cut. Both actual
coordinate directions are checked. Scheme-theoretic saturation at the
original A is separate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial (C X)
universe u
variable (K : Type u) [Field K]

def firstUCutCoeff : OldUBase K →+* FirstUProductCut K :=
  (firstUProductCutRead K).comp MvPolynomial.C
def firstUCutA : FirstUProductCut K := firstUProductCutRead K (firstUProdA K)

private theorem firstUCut_X_read :
    firstUProductCutRead K (firstUProdX K) = firstUCutA K + firstUCutCoeff K (oldUP K) := by
  change firstUProductCutRead K (firstUProdX K) =
    firstUProductCutRead K (firstUProdX K - MvPolynomial.C (oldUP K)) +
      firstUProductCutRead K (MvPolynomial.C (oldUP K))
  rw [map_sub, sub_add_cancel]

private theorem firstUCut_B_read :
    firstUProductCutRead K (firstUProdB K) = firstUCutCoeff K (oldUV K) * firstUCutA K := by
  apply sub_eq_zero.mp
  change firstUProductCutRead K (firstUProdB K) -
    firstUProductCutRead K (MvPolynomial.C (oldUV K)) * firstUProductCutRead K (firstUProdA K) = 0
  rw [← map_mul, ← map_sub]
  have hb : firstUProdWireB K ∈ firstUProdWireIdeal K := Ideal.subset_span (by simp)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hb

private theorem firstUCut_Y_read :
    firstUProductCutRead K (firstUProdY K) =
      firstUCutCoeff K (oldUV K) * firstUCutA K + firstUCutCoeff K (oldUS K) := by
  rw [← firstUCut_B_read]
  change firstUProductCutRead K (firstUProdY K) =
    firstUProductCutRead K (firstUProdY K - MvPolynomial.C (oldUS K)) +
      firstUProductCutRead K (MvPolynomial.C (oldUS K))
  rw [map_sub, sub_add_cancel]

private theorem firstUCut_innerC_read :
    firstUProductCutRead K (firstUProdC K) = firstUCutA K + 2 * firstUCutCoeff K (oldUP K) := by
  rw [firstUProdC, map_add, firstUCut_X_read]
  change firstUCutA K + firstUCutCoeff K (oldUP K) + firstUCutCoeff K (oldUP K) = _
  ring

private theorem firstUCut_D_read :
    firstUProductCutRead K (firstUProdD K) =
      firstUCutCoeff K (oldUV K) * firstUCutA K * firstUCutCoeff K (oldUZ K) +
        2 * firstUCutCoeff K (oldUQ K) := by
  let f := firstUCutCoeff K
  let a := firstUCutA K
  change firstUProductCutRead K (firstUProdD K) =
    f (oldUV K) * a * f (oldUZ K) + 2 * f (oldUQ K)
  calc
    _ = f (oldUZ K) * (firstUProductCutRead K (firstUProdY K) + f (oldUS K)) +
        f (2 * oldUSigma K 5) := by
      change firstUProductCutRead K (firstUProdD K) =
        firstUProductCutRead K (MvPolynomial.C (oldUZ K)) *
          (firstUProductCutRead K (firstUProdY K) + firstUProductCutRead K (MvPolynomial.C (oldUS K))) +
            firstUProductCutRead K (MvPolynomial.C (2 * oldUSigma K 5))
      simp only [firstUProdD, map_mul, map_add]
    _ = _ := by
      rw [firstUCut_Y_read, oldUQ_original]
      simp only [map_add, map_mul, map_ofNat]
      ring

theorem actual_oldU_rel_in_firstUCut :
    firstUCutA K * firstUCutCoeff K (oldUH K) +
      firstUCutCoeff K (2 * (oldUP K + oldUV K * oldUQ K)) = 0 := by
  calc
    _ = firstUProductCutRead K (firstUProdC K) +
        firstUCutCoeff K (oldUV K) * firstUProductCutRead K (firstUProdD K) := by
      rw [firstUCut_innerC_read, firstUCut_D_read]
      simp only [oldUH, map_add, map_mul, map_pow, map_one, map_ofNat]
      ring
    _ = firstUProductCutRead K (firstUProdWireC K) := by
      change firstUProductCutRead K (firstUProdC K) +
        firstUProductCutRead K (MvPolynomial.C (oldUV K)) * firstUProductCutRead K (firstUProdD K) = _
      rw [firstUProdWireC, map_add, map_mul]
    _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private def oldURawToFirstUCut : Polynomial (OldUBase K) →+* FirstUProductCut K :=
  Polynomial.eval₂RingHom (firstUCutCoeff K) (firstUCutA K)
private theorem oldURawToFirstUCut_C (b : OldUBase K) :
    oldURawToFirstUCut K (C b) = firstUCutCoeff K b := Polynomial.eval₂_C _ _
private theorem oldURawToFirstUCut_X :
    oldURawToFirstUCut K X = firstUCutA K := Polynomial.eval₂_X _ _

private theorem oldURawToFirstUCut_kills : oldUIdeal K ≤ RingHom.ker (oldURawToFirstUCut K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = oldURelation K := Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simpa only [oldURelation, map_mul, map_add, oldURawToFirstUCut_C, oldURawToFirstUCut_X]
    using actual_oldU_rel_in_firstUCut K

def oldUChartToFirstUCut : OldUChart K →+* FirstUProductCut K :=
  Ideal.Quotient.lift (oldUIdeal K) (oldURawToFirstUCut K)
    (fun _ h => RingHom.mem_ker.mp (oldURawToFirstUCut_kills K h))

theorem oldUChartToFirstUCut_C (b : OldUBase K) :
    oldUChartToFirstUCut K (oldUCoeff K b) = firstUCutCoeff K b := oldURawToFirstUCut_C K b
theorem oldUChartToFirstUCut_A : oldUChartToFirstUCut K (oldUA K) = firstUCutA K :=
  oldURawToFirstUCut_X K

theorem firstUCutToChart_roundtrip :
    (firstUProductCutToChart K).comp (oldUChartToFirstUCut K) = RingHom.id (OldUChart K) := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro b
    change firstUProductCutToChart K (oldUChartToFirstUCut K (oldUCoeff K b)) = oldUCoeff K b
    rw [oldUChartToFirstUCut_C]
    change firstUProductCutToChart K (firstUProductCutRead K (MvPolynomial.C b)) = _
    rw [firstUProductCutToChart_read, firstURawToChart_C]
  · change firstUProductCutToChart K (oldUChartToFirstUCut K (oldUA K)) = oldUA K
    rw [oldUChartToFirstUCut_A]
    change firstUProductCutToChart K (firstUProductCutRead K (firstUProdA K)) = _
    rw [firstUProductCutToChart_read, firstURawToChart_A]

theorem oldUChartToCut_roundtrip :
    (oldUChartToFirstUCut K).comp (firstUProductCutToChart K) = RingHom.id (FirstUProductCut K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro b
    change oldUChartToFirstUCut K (firstUProductCutToChart K (firstUProductCutRead K
      (MvPolynomial.C b))) = firstUCutCoeff K b
    rw [firstUProductCutToChart_read, firstURawToChart_C, oldUChartToFirstUCut_C]
  · intro j
    cases j
    · change oldUChartToFirstUCut K (firstUProductCutToChart K (firstUProductCutRead K
        (firstUProdX K))) = firstUProductCutRead K (firstUProdX K)
      rw [firstUProductCutToChart_read, firstURawToChart_X, map_add, oldUChartToFirstUCut_A,
        oldUChartToFirstUCut_C, ← firstUCut_X_read]
    · change oldUChartToFirstUCut K (firstUProductCutToChart K (firstUProductCutRead K
        (firstUProdY K))) = firstUProductCutRead K (firstUProdY K)
      rw [firstUProductCutToChart_read, firstURawToChart_Y, map_add, map_mul,
        oldUChartToFirstUCut_A, oldUChartToFirstUCut_C, oldUChartToFirstUCut_C, ← firstUCut_Y_read]

def actualFirstUCutEquiv : FirstUProductCut K ≃+* OldUChart K :=
  RingEquiv.ofRingHom (firstUProductCutToChart K) (oldUChartToFirstUCut K)
    (firstUCutToChart_roundtrip K) (oldUChartToCut_roundtrip K)

#print axioms actual_oldU_rel_in_firstUCut
#print axioms oldUChartToFirstUCut_C
#print axioms oldUChartToFirstUCut_A
#print axioms firstUCutToChart_roundtrip
#print axioms oldUChartToCut_roundtrip
#print axioms actualFirstUCutEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
