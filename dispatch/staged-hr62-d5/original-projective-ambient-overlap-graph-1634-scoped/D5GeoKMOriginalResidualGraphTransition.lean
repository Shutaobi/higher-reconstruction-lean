import D5GeoKMOriginalResidualAmbientTransition
import D5GeoKMUniversalResidualAmbientKernel

/-! The literal ambient flip commutes with the original graph on the
common old dense D(P_v). Consequently it transports the actual affine
graph kernel on the whole overlap where the switched ratios are units.
No graph closure after completing the base is used. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal UniversalResidual
open scoped BigOperators
variable (K : Type u) [Field K]

private theorem oldTailRatio_pair [CharZero K] (j : Fin 4) :
    (gY K * oldInvSuffix K j.castSucc) *
      (gCoeff K (suffixAt K j.castSucc) * gInvY K) = 1 := by
  calc
    _ = (gY K * gInvY K) * (gCoeff K (suffixAt K j.castSucc) * oldInvSuffix K j.castSucc) := by
      ac_rfl
    _ = 1 := by rw [universal_w4_old_dense_y_unit, oldSuffixMulInv, one_mul]

private def denseRatioInverse (r : Fin 5) (j : Fin 4) : OldVDense K :=
  if j.castSucc < r then gY K * oldInvSuffix K j.castSucc
  else gCoeff K (suffixAt K j.castSucc) * gInvY K

private theorem denseRatio_mul_inverse [CharZero K] (r : Fin 5) (j : Fin 4) :
    originalDenseRatioAt K r j * denseRatioInverse K r j = 1 := by
  by_cases h : j.castSucc < r
  · simp only [originalDenseRatioAt, denseRatioInverse, if_pos h]
    exact (mul_comm _ _).trans (oldTailRatio_pair K j)
  · simp only [originalDenseRatioAt, denseRatioInverse, if_neg h]
    exact oldTailRatio_pair K j

theorem original_graph_flip_read [CharZero K] (r s : Fin 5) (j : Fin 4) (hj : j ∈ changingSlots r s) :
    originalDenseRatioAt K r j * originalDenseRatioAt K s j = 1 := by
  have h := (mem_changingSlots r s j).mp hj
  simp only [originalDenseRatioAt, if_neg (not_lt_of_ge h.1), if_pos h.2]
  exact oldTailRatio_pair K j

theorem original_graph_fixed_read (r s : Fin 5) (hrs : r ≤ s)
    (j : Fin 4) (hj : j ∉ changingSlots r s) :
    originalDenseRatioAt K r j = originalDenseRatioAt K s j := by
  by_cases h : j.castSucc < r
  · have hs : j.castSucc < s := lt_of_lt_of_le h hrs
    simp only [originalDenseRatioAt, if_pos h, if_pos hs]
  · have hs : ¬ j.castSucc < s := fun hv =>
      hj ((mem_changingSlots r s j).mpr ⟨le_of_not_gt h, hv⟩)
    simp only [originalDenseRatioAt, if_neg h, if_neg hs]

private theorem gammaOriginal_X (r : Fin 5) (j : Fin 4) :
    ambientResidualActualGamma K r (MvPolynomial.X j) = originalDenseRatioAt K r j := by
  simp only [ambientResidualActualGamma, MvPolynomial.eval₂Hom_X']
private theorem gammaOriginal_C (r : Fin 5) (a : OldVChart K) :
    ambientResidualActualGamma K r (MvPolynomial.C a) = oldVOpen K a := by
  simp only [ambientResidualActualGamma, MvPolynomial.eval₂Hom_C]

variable [CharZero K]

private theorem gammaDen_mul_inverse (r : Fin 5) (J : Finset (Fin 4)) :
    ambientResidualActualGamma K r (switchDenominator K J) *
      (∏ j ∈ J, denseRatioInverse K r j) = 1 := by
  simp only [switchDenominator, map_prod]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  rw [gammaOriginal_X, denseRatio_mul_inverse]

private theorem gammaDen_unit (r : Fin 5) (J : Finset (Fin 4)) :
    IsUnit (ambientResidualActualGamma K r (switchDenominator K J)) := by
  let a := ambientResidualActualGamma K r (switchDenominator K J)
  let b := ∏ j ∈ J, denseRatioInverse K r j
  have h : a * b = 1 := gammaDen_mul_inverse K r J
  exact ⟨⟨a, b, h, (mul_comm _ _).trans h⟩, rfl⟩

def localizedGraphGamma (r : Fin 5) (J : Finset (Fin 4)) : AmbientOverlap K J →+* OldVDense K :=
  IsLocalization.Away.lift (S := AmbientOverlap K J) (g := ambientResidualActualGamma K r)
    (switchDenominator K J) (gammaDen_unit K r J)

private theorem localizedGraphGamma_read (r : Fin 5) (J : Finset (Fin 4)) (a : Ambient K) :
    localizedGraphGamma K r J (ambientOpen K J a) = ambientResidualActualGamma K r a :=
  IsLocalization.Away.lift_eq (S := AmbientOverlap K J) (g := ambientResidualActualGamma K r)
    (switchDenominator K J) (gammaDen_unit K r J) a
theorem localizedGraphGamma_C (r : Fin 5) (J : Finset (Fin 4)) (a : OldVChart K) :
    localizedGraphGamma K r J (ambientOpen K J (MvPolynomial.C a)) = oldVOpen K a :=
  (localizedGraphGamma_read K r J _).trans (gammaOriginal_C K r a)
theorem localizedGraphGamma_X (r : Fin 5) (J : Finset (Fin 4)) (j : Fin 4) :
    localizedGraphGamma K r J (ratioCoordinate K J j) = originalDenseRatioAt K r j :=
  (localizedGraphGamma_read K r J _).trans (gammaOriginal_X K r j)

theorem localizedGraphGamma_flip (r s : Fin 5) (j : Fin 4) (hj : j ∈ changingSlots r s) :
    localizedGraphGamma K s (changingSlots r s) (inverseRatioCoordinate K (changingSlots r s) j) =
      originalDenseRatioAt K r j := by
  let J := changingSlots r s
  let a := originalDenseRatioAt K r j
  let b := originalDenseRatioAt K s j
  let v := localizedGraphGamma K s J (inverseRatioCoordinate K J j)
  have ha : a * b = 1 := original_graph_flip_read K r s j hj
  have hb : b * v = 1 := by
    have e := congrArg (localizedGraphGamma K s J) (ratioCoordinate_mul_inverse K J j hj)
    rw [map_mul, map_one, localizedGraphGamma_X] at e
    exact e
  change v = a
  calc
    _ = (a * b) * v := by rw [ha, one_mul]
    _ = a * (b * v) := mul_assoc _ _ _
    _ = _ := by rw [hb, mul_one]

theorem original_graph_ambient_transition (r s : Fin 5) (hrs : r ≤ s) :
    (localizedGraphGamma K s (changingSlots r s)).comp
      (ambientProjectiveSwitch K (changingSlots r s)) =
        localizedGraphGamma K r (changingSlots r s) := by
  let J := changingSlots r s
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change localizedGraphGamma K s J (ambientProjectiveSwitch K J (ambientOpen K J (MvPolynomial.C a))) =
      localizedGraphGamma K r J (ambientOpen K J (MvPolynomial.C a))
    rw [ambientProjectiveSwitch_C, localizedGraphGamma_C, localizedGraphGamma_C]
  · intro j
    change localizedGraphGamma K s J (ambientProjectiveSwitch K J (ratioCoordinate K J j)) =
      localizedGraphGamma K r J (ratioCoordinate K J j)
    by_cases hj : j ∈ J
    · rw [ambientProjectiveSwitch_ratio, switchedCoordinate, if_pos hj, localizedGraphGamma_X]
      exact localizedGraphGamma_flip K r s j hj
    · rw [ambientProjectiveSwitch_ratio, switchedCoordinate, if_neg hj,
        localizedGraphGamma_X, localizedGraphGamma_X]
      exact (original_graph_fixed_read K r s hrs j hj).symm

theorem original_graph_ambient_kernel_transport (r s : Fin 5) (hrs : r ≤ s) :
    Ideal.comap (ambientProjectiveSwitch K (changingSlots r s))
      (RingHom.ker (localizedGraphGamma K s (changingSlots r s))) =
        RingHom.ker (localizedGraphGamma K r (changingSlots r s)) := by
  ext z
  change (ambientProjectiveSwitch K (changingSlots r s) z ∈
    RingHom.ker (localizedGraphGamma K s (changingSlots r s))) ↔
      z ∈ RingHom.ker (localizedGraphGamma K r (changingSlots r s))
  rw [RingHom.mem_ker, RingHom.mem_ker]
  have h := DFunLike.congr_fun (original_graph_ambient_transition K r s hrs) z
  change localizedGraphGamma K s (changingSlots r s)
    (ambientProjectiveSwitch K (changingSlots r s) z) =
      localizedGraphGamma K r (changingSlots r s) z at h
  rw [h]

#print axioms original_graph_flip_read
#print axioms original_graph_fixed_read
#print axioms localizedGraphGamma_C
#print axioms localizedGraphGamma_X
#print axioms original_graph_ambient_transition
#print axioms original_graph_ambient_kernel_transport

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
