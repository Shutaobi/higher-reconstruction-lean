import D5GeoKMUniversalResidualAmbientKernel
import D5GeoKMResidualUniversalIncidenceSpecialization
import D5GeoKMResidualPivotPointCover

/-!
Start with all sixteen actual standard frames of the four residual
projective factors over the original first v=1 chart. Their evaluations
normalize the literal old pair [Y' : tail_j], and the five monotone
frames agree with the existing named pivot evaluation maps. Incidence is
then read through the already defined universal kernel and the exact
native pullback square; no kernel is recomputed after specialization.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal W4NativeSpecialization
open scoped BigOperators
universe u v
variable (K : Type u) [Field K]

def actualOriginalVFrameU (frame : Fin 4 → Bool) (j : Fin 4) : ResidualAmbient K :=
  if frame j = true then 1 else MvPolynomial.X j

def actualOriginalVFrameV (frame : Fin 4 → Bool) (j : Fin 4) : ResidualAmbient K :=
  if frame j = true then MvPolynomial.X j else 1

def actualOriginalVFrameVar (frame : Fin 4 → Bool) (j : Fin 4) : OldVDense K :=
  if frame j = true then gCoeff K (suffixAt K j.castSucc) * gInvY K
  else gY K * oldInvSuffix K j.castSucc

def actualOriginalVFrameScale (frame : Fin 4 → Bool) (j : Fin 4) : OldVDense K :=
  if frame j = true then gInvY K else oldInvSuffix K j.castSucc

def actualOriginalVFrameRead (frame : Fin 4 → Bool) : ResidualAmbient K →+* OldVDense K :=
  MvPolynomial.eval₂Hom (oldVOpen K) (actualOriginalVFrameVar K frame)

def actualOriginalVFrameOfPivot (r : Fin 5) : Fin 4 → Bool :=
  fun j => decide (j.castSucc < r)

private theorem actualOriginalVFrameRead_C (frame : Fin 4 → Bool) (x : OldVChart K) :
    actualOriginalVFrameRead K frame (MvPolynomial.C x) = oldVOpen K x :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem actualOriginalVFrameRead_X (frame : Fin 4 → Bool) (j : Fin 4) :
    actualOriginalVFrameRead K frame (MvPolynomial.X j) = actualOriginalVFrameVar K frame j :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem actualOriginalVFrame_tail (j : Fin 4) :
    oldVOpen K (universalResidualTail K j) = gCoeff K (suffixAt K j.castSucc) := by
  change oldVOpen K (∏ k ∈ (Finset.univ : Finset (Fin 5)).filter (fun k => j.castSucc < k),
    oldVCoeff K (ell K k)) = _
  rw [map_prod]
  change (∏ k ∈ (Finset.univ : Finset (Fin 5)).filter (fun k => j.castSucc < k),
    gCoeff K (ell K k)) = _
  rw [← map_prod, Finset.prod_filter, Fin.prod_univ_five]
  rfl

variable [CharZero K]

theorem actualOriginalVFrame_read_U (frame : Fin 4 → Bool) (j : Fin 4) :
    actualOriginalVFrameRead K frame (actualOriginalVFrameU K frame j) =
      actualOriginalVFrameScale K frame j *
        actualOriginalVFrameRead K frame (MvPolynomial.C (oldVY K)) := by
  rw [actualOriginalVFrameRead_C]
  change actualOriginalVFrameRead K frame (actualOriginalVFrameU K frame j) =
    actualOriginalVFrameScale K frame j * gY K
  by_cases h : frame j = true
  · rw [actualOriginalVFrameU, if_pos h, map_one, actualOriginalVFrameScale, if_pos h]
    exact (universal_w4_old_dense_y_unit K).symm.trans (mul_comm _ _)
  · rw [actualOriginalVFrameU, if_neg h, actualOriginalVFrameScale, if_neg h,
      actualOriginalVFrameRead_X, actualOriginalVFrameVar, if_neg h, mul_comm]

omit [CharZero K] in
theorem actualOriginalVFrame_read_V (frame : Fin 4 → Bool) (j : Fin 4) :
    actualOriginalVFrameRead K frame (actualOriginalVFrameV K frame j) =
      actualOriginalVFrameScale K frame j *
        actualOriginalVFrameRead K frame (MvPolynomial.C (universalResidualTail K j)) := by
  rw [actualOriginalVFrameRead_C, actualOriginalVFrame_tail]
  by_cases h : frame j = true
  · rw [actualOriginalVFrameV, if_pos h, actualOriginalVFrameScale, if_pos h,
      actualOriginalVFrameRead_X, actualOriginalVFrameVar, if_pos h, mul_comm]
  · rw [actualOriginalVFrameV, if_neg h, map_one, actualOriginalVFrameScale, if_neg h]
    exact (oldSuffixMulInv K j.castSucc).symm.trans (mul_comm _ _)

omit [CharZero K] in
theorem actualOriginalVFrame_named_pivot (r : Fin 5) :
    actualOriginalVFrameRead K (actualOriginalVFrameOfPivot r) = ambientResidualActualGamma K r := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change actualOriginalVFrameRead K (actualOriginalVFrameOfPivot r) (MvPolynomial.C a) =
      ambientResidualActualGamma K r (MvPolynomial.C a)
    rw [actualOriginalVFrameRead_C]
    exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro j
    change actualOriginalVFrameRead K (actualOriginalVFrameOfPivot r) (MvPolynomial.X j) =
      ambientResidualActualGamma K r (MvPolynomial.X j)
    have hr : ambientResidualActualGamma K r (MvPolynomial.X j) = originalDenseRatioAt K r j :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [actualOriginalVFrameRead_X, hr]
    by_cases h : j.castSucc < r <;>
      simp [actualOriginalVFrameVar, actualOriginalVFrameOfPivot, originalDenseRatioAt, h]

abbrev ActualOriginalVFrameCut (frame : Fin 4 → Bool) :=
  ResidualAmbient K ⧸ RingHom.ker (actualOriginalVFrameRead K frame)

theorem actualOriginalVFrame_incidence_in_kernel (frame : Fin 4 → Bool) (j : Fin 3) :
    actualOriginalVFrameV K frame j.castSucc * actualOriginalVFrameU K frame j.succ -
      MvPolynomial.C (universalResidualFactor K j.succ.castSucc) *
        actualOriginalVFrameU K frame j.castSucc * actualOriginalVFrameV K frame j.succ ∈
      RingHom.ker (actualOriginalVFrameRead K frame) :=
  universalResidualIncidence_mem_original_graph_kernel MvPolynomial.C
    (actualOriginalVFrameRead K frame) (actualOriginalVFrameU K frame) (actualOriginalVFrameV K frame)
    (actualOriginalVFrameScale K frame) (actualOriginalVFrame_read_U K frame)
    (actualOriginalVFrame_read_V K frame) j

/-- For every field-valued point of the exact native pullback of any
original standard frame cut, one of the original five pivot denominator
patterns holds. The field may be the residue field of any prime. -/
theorem actualOriginalVFrame_native_pivot_cover {F : Type v} [Field F]
    (c : K) (i : {z : K // z ^ 2 = -1}) (frame : Fin 4 → Bool)
    (point : ActualOriginalVFrameCut K frame →+* F) (native : VChart c i →+* F)
    (hSquare : point.comp ((Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))).comp
      MvPolynomial.C) = native.comp (w4OldNative c i)) :
    ∃ r : Fin 5, OnResidualPivot
      (fun j => point (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
        (actualOriginalVFrameU K frame j)))
      (fun j => point (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
        (actualOriginalVFrameV K frame j))) r := by
  let q := Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
  let U := actualOriginalVFrameU K frame
  let V := actualOriginalVFrameV K frame
  have hnorm : ∀ j, point (q (U j)) ≠ 0 ∨ point (q (V j)) ≠ 0 := by
    intro j
    by_cases hj : frame j = true
    · left
      change point (q (actualOriginalVFrameU K frame j)) ≠ 0
      rw [actualOriginalVFrameU, if_pos hj, map_one, map_one]
      exact one_ne_zero
    · right
      change point (q (actualOriginalVFrameV K frame j)) ≠ 0
      rw [actualOriginalVFrameV, if_neg hj, map_one, map_one]
      exact one_ne_zero
  exact actual_residual_five_pivot_point_cover c i native
    (fun j => point (q (U j))) (fun j => point (q (V j))) hnorm
    (universalResidualIncidence_reads_native_pullback_point c i MvPolynomial.C
      (actualOriginalVFrameRead K frame) point native hSquare U V (actualOriginalVFrameScale K frame)
      (actualOriginalVFrame_read_U K frame) (actualOriginalVFrame_read_V K frame))

#print axioms actualOriginalVFrame_named_pivot
#print axioms actualOriginalVFrame_incidence_in_kernel
#print axioms actualOriginalVFrame_native_pivot_cover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
