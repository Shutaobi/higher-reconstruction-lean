import D5GeoKMUniversalFirstFullWireOverlapEquiv
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
The full first-projective overlap preserves the *marked open* for the
sixth chart: its P_u pulls back to U^{-5} P_v. The cleared H pulls back
to U^{-2} Y'. These are identities on the entire original reciprocal
overlap, before localizing at P_u, P_v, or H.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private def fullUBaseRead : OldUBase K →+* FullFirstUReciprocal K :=
  (fullFirstURawRead K).comp MvPolynomial.C
private def fullVBaseRead : OldUBase K →+* FullFirstVReciprocal K :=
  (fullFirstVRawRead K).comp MvPolynomial.C
private def fullUBaseOnV : OldUBase K →+* FullFirstVReciprocal K :=
  (actualFirstFullWireOverlapEquiv K).toRingHom.comp (fullUBaseRead K)

private theorem fullUBaseOnV_V : fullUBaseOnV K (oldUV K) = fullFirstVInverse K :=
  actualFirstFullWireOverlapEquiv_ratio K
private theorem fullUBaseOnV_root (j : Fin 5) :
    fullUBaseOnV K (oldURoot K j) = fullVBaseRead K (oldURoot K j) :=
  actualFirstFullWireOverlapEquiv_root K j
private theorem fullUBaseOnV_Z : fullUBaseOnV K (oldUZ K) = fullVBaseRead K (oldUZ K) :=
  actualFirstFullWireOverlapEquiv_Z K

private theorem fullV_ratio_inverse_mul : fullFirstVInverse K * fullVBaseRead K (oldUV K) = 1 :=
  (mul_comm _ _).trans (fullFirstV_mul_inverse K)

private theorem fullUBaseOnV_lambda (j : Fin 5) :
    fullUBaseOnV K (oldULambda K j) =
      fullFirstVInverse K * fullVBaseRead K (oldURoot K j + oldUV K) := by
  rw [oldULambda, map_add, map_one, map_mul, fullUBaseOnV_root, fullUBaseOnV_V, map_add, mul_add,
    fullV_ratio_inverse_mul, add_comm 1, mul_comm (fullVBaseRead K (oldURoot K j))]

/-- The old products are compared by an already invertible power of the
projective ratio, not made units to prove the comparison. -/
theorem actualFirstFullWireOverlapEquiv_Pu :
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (MvPolynomial.C (oldUPu K))) =
      fullFirstVInverse K ^ 5 *
        fullFirstVRawRead K (MvPolynomial.C (firstVParamProduct K)) := by
  change fullUBaseOnV K (oldUPu K) =
    fullFirstVInverse K ^ 5 * fullVBaseRead K (firstVParamProduct K)
  simp only [oldUPu, firstVParamProduct, map_prod, fullUBaseOnV_lambda]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem actualFirstFullWireOverlapEquiv_H :
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (MvPolynomial.C (oldUH K))) =
      fullFirstVRawRead K (MvPolynomial.C (oldUZ K + oldUV K ^ 2)) * fullFirstVInverse K ^ 2 := by
  change fullUBaseOnV K (oldUH K) =
    fullVBaseRead K (oldUZ K + oldUV K ^ 2) * fullFirstVInverse K ^ 2
  simp only [oldUH, map_add, map_one, map_mul, map_pow, fullUBaseOnV_V, fullUBaseOnV_Z]
  let v := fullFirstVInverse K
  let u := fullVBaseRead K (oldUV K)
  let z := fullVBaseRead K (oldUZ K)
  change 1 + v ^ 2 * z = (z + u ^ 2) * v ^ 2
  have hp : u ^ 2 * v ^ 2 = 1 := by
    rw [← mul_pow]
    change (fullFirstVRawRead K (firstFullWireRatio K) * fullFirstVInverse K) ^ 2 = 1
    rw [fullFirstV_mul_inverse, one_pow]
  calc
    _ = u ^ 2 * v ^ 2 + v ^ 2 * z := by rw [hp]
    _ = _ := by ring

private theorem fullFirstV_inverse_pow_basicOpen_top :
    PrimeSpectrum.basicOpen (fullFirstVInverse K ^ 5) = ⊤ := by
  have he : (fullFirstVRawRead K (firstFullWireRatio K) ^ 5) * (fullFirstVInverse K ^ 5) = 1 := by
    rw [← mul_pow, fullFirstV_mul_inverse, one_pow]
  have ht : (⊤ : TopologicalSpace.Opens (PrimeSpectrum (FullFirstVReciprocal K))) =
      PrimeSpectrum.basicOpen (fullFirstVRawRead K (firstFullWireRatio K) ^ 5) ⊓
        PrimeSpectrum.basicOpen (fullFirstVInverse K ^ 5) := by
    rw [← PrimeSpectrum.basicOpen_mul, he, PrimeSpectrum.basicOpen_one]
  apply top_unique
  exact ht.le.trans inf_le_right

/-- The reciprocal identification carries the original D(P_u) to the
original D(P_v) inside the full first projective intersection. -/
theorem actualFirstFullWireOverlapEquiv_Pu_basicOpen :
    TopologicalSpace.Opens.comap
      (PrimeSpectrum.comap (actualFirstFullWireOverlapEquiv K).toRingHom)
      (PrimeSpectrum.basicOpen (fullFirstURawRead K (MvPolynomial.C (oldUPu K)))) =
    PrimeSpectrum.basicOpen (fullFirstVRawRead K (MvPolynomial.C (firstVParamProduct K))) := by
  rw [PrimeSpectrum.comap_basicOpen]
  change PrimeSpectrum.basicOpen
      (actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (MvPolynomial.C (oldUPu K)))) = _
  rw [actualFirstFullWireOverlapEquiv_Pu, PrimeSpectrum.basicOpen_mul,
    fullFirstV_inverse_pow_basicOpen_top, top_inf_eq]

#print axioms actualFirstFullWireOverlapEquiv_Pu
#print axioms actualFirstFullWireOverlapEquiv_H
#print axioms actualFirstFullWireOverlapEquiv_Pu_basicOpen

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
