import D5GeoKMUniversalRawFirstProjectiveReciprocal
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The literal raw ambient first reciprocity in any fixed residual
projective frame. All four original marked residual coordinates are
fixed. Before either first wire cut, the marked P_u is carried to exactly
U⁻⁵ P_v, hence their principal opens on the same raw reciprocal ambient
agree. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private def rawFirstBaseRead : OldUBase K →+* FirstRawProjectiveReciprocal K :=
  (firstRawProjectiveRead K).comp MvPolynomial.C

private def rawFirstBaseFlip : OldUBase K →+* FirstRawProjectiveReciprocal K :=
  (firstRawProjectiveFlip K).comp (rawFirstBaseRead K)

private theorem rawFirstBaseFlip_V : rawFirstBaseFlip K (oldUV K) = firstRawProjectiveInverse K :=
  firstRawProjectiveFlip_ratio K

private theorem rawFirstBaseFlip_root (j : Fin 5) :
    rawFirstBaseFlip K (oldURoot K j) = rawFirstBaseRead K (oldURoot K j) :=
  firstRawProjectiveFlip_root K j

private theorem rawFirstInverse_mul_ratio :
    firstRawProjectiveInverse K * rawFirstBaseRead K (oldUV K) = 1 :=
  (mul_comm _ _).trans (firstRawProjective_ratio_mul_inverse K)

private theorem rawFirstBaseFlip_lambda (j : Fin 5) :
    rawFirstBaseFlip K (oldULambda K j) =
      firstRawProjectiveInverse K * rawFirstBaseRead K (oldURoot K j + oldUV K) := by
  rw [oldULambda, map_add, map_one, map_mul, rawFirstBaseFlip_root, rawFirstBaseFlip_V, map_add, mul_add,
    rawFirstInverse_mul_ratio, add_comm 1, mul_comm (rawFirstBaseRead K (oldURoot K j))]

theorem firstRawProjectiveFlip_Pu :
    firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (oldUPu K))) =
      firstRawProjectiveInverse K ^ 5 *
        firstRawProjectiveRead K (MvPolynomial.C (firstVParamProduct K)) := by
  change rawFirstBaseFlip K (oldUPu K) =
    firstRawProjectiveInverse K ^ 5 * rawFirstBaseRead K (firstVParamProduct K)
  simp only [oldUPu, firstVParamProduct, map_prod, rawFirstBaseFlip_lambda]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

abbrev FirstRawReciprocalFourAmbient := MvPolynomial (Fin 4) (FirstRawProjectiveReciprocal K)

def firstRawReciprocalFourFlip : FirstRawReciprocalFourAmbient K →+* FirstRawReciprocalFourAmbient K :=
  MvPolynomial.map (firstRawProjectiveFlip K)

theorem firstRawReciprocalFourFlip_C (a : FirstRawProjectiveReciprocal K) :
    firstRawReciprocalFourFlip K (MvPolynomial.C a) = MvPolynomial.C (firstRawProjectiveFlip K a) :=
  MvPolynomial.map_C _ _

theorem firstRawReciprocalFourFlip_X (j : Fin 4) :
    firstRawReciprocalFourFlip K (MvPolynomial.X j) = MvPolynomial.X j :=
  MvPolynomial.map_X _ _

private theorem firstRawReciprocalFourFlip_roundtrip :
    (firstRawReciprocalFourFlip K).comp (firstRawReciprocalFourFlip K) =
      RingHom.id (FirstRawReciprocalFourAmbient K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change firstRawReciprocalFourFlip K (firstRawReciprocalFourFlip K (MvPolynomial.C a)) = MvPolynomial.C a
    rw [firstRawReciprocalFourFlip_C, firstRawReciprocalFourFlip_C]
    exact congrArg MvPolynomial.C (DFunLike.congr_fun (firstRawProjectiveFlip_roundtrip K) a)
  · intro j
    change firstRawReciprocalFourFlip K (firstRawReciprocalFourFlip K (MvPolynomial.X j)) = MvPolynomial.X j
    rw [firstRawReciprocalFourFlip_X, firstRawReciprocalFourFlip_X]

def firstRawReciprocalFourEquiv : FirstRawReciprocalFourAmbient K ≃+* FirstRawReciprocalFourAmbient K :=
  RingEquiv.ofRingHom (firstRawReciprocalFourFlip K) (firstRawReciprocalFourFlip K)
    (firstRawReciprocalFourFlip_roundtrip K) (firstRawReciprocalFourFlip_roundtrip K)

def firstRawReciprocalFourPu : FirstRawReciprocalFourAmbient K :=
  MvPolynomial.C (firstRawProjectiveRead K (MvPolynomial.C (oldUPu K)))

def firstRawReciprocalFourPv : FirstRawReciprocalFourAmbient K :=
  MvPolynomial.C (firstRawProjectiveRead K (MvPolynomial.C (firstVParamProduct K)))

theorem firstRawReciprocalFourEquiv_Pu :
    firstRawReciprocalFourEquiv K (firstRawReciprocalFourPu K) =
      MvPolynomial.C (firstRawProjectiveInverse K ^ 5) * firstRawReciprocalFourPv K := by
  change firstRawReciprocalFourFlip K (MvPolynomial.C (firstRawProjectiveRead K (MvPolynomial.C (oldUPu K)))) = _
  rw [firstRawReciprocalFourFlip_C, firstRawProjectiveFlip_Pu, map_mul, firstRawReciprocalFourPv]

theorem firstRawReciprocalFourEquiv_Pu_basicOpen :
    TopologicalSpace.Opens.comap (PrimeSpectrum.comap (firstRawReciprocalFourEquiv K).toRingHom)
        (PrimeSpectrum.basicOpen (firstRawReciprocalFourPu K)) =
      PrimeSpectrum.basicOpen (firstRawReciprocalFourPv K) := by
  rw [PrimeSpectrum.comap_basicOpen]
  change PrimeSpectrum.basicOpen (firstRawReciprocalFourEquiv K (firstRawReciprocalFourPu K)) = _
  rw [firstRawReciprocalFourEquiv_Pu]
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p
  change p ∈ PrimeSpectrum.basicOpen (MvPolynomial.C (firstRawProjectiveInverse K ^ 5) *
    firstRawReciprocalFourPv K) ↔ p ∈ PrimeSpectrum.basicOpen (firstRawReciprocalFourPv K)
  have hu : IsUnit (MvPolynomial.C (firstRawProjectiveInverse K ^ 5) : FirstRawReciprocalFourAmbient K) :=
    IsUnit.map MvPolynomial.C ((firstRawProjectiveInverse_isUnit K).pow 5)
  simp only [PrimeSpectrum.mem_basicOpen, Ideal.unit_mul_mem_iff_mem p.asIdeal hu]

#print axioms firstRawProjectiveFlip_Pu
#print axioms firstRawReciprocalFourFlip_C
#print axioms firstRawReciprocalFourFlip_X
#print axioms firstRawReciprocalFourEquiv_Pu
#print axioms firstRawReciprocalFourEquiv_Pu_basicOpen

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
