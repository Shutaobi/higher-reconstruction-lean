import D5GeoKMUniversalResidualAmbientKernel

/-! Actual generation of every universal residual pivot by the four
old projective chart variables and the old affine coordinates.
At the first pivot p is read from −x′/2; at the last pivot q=y′.
The intermediate pivots use the original nearest two ratio slots. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal
variable (K : Type u) [Field K]

private def priorIndex (r : Fin 5) (_hr : r.val ≠ 0) : Fin 4 :=
  ⟨r.val - 1, by have h := r.isLt; omega⟩
private def nextIndex (r : Fin 5) (hr : r.val < 4) : Fin 4 := ⟨r.val, hr⟩

private theorem emptyStrictBefore (r : Fin 5) (hr : r.val ≠ 0) :
    strictBetween K (priorIndex r hr).castSucc r = 1 := by
  let j : Fin 5 := (priorIndex r hr).castSucc
  have hk (k : Fin 5) : ¬ (j < k ∧ k < r) := by
    change ¬ (r.val - 1 < k.val ∧ k.val < r.val)
    omega
  change (if j < (0 : Fin 5) ∧ (0 : Fin 5) < r then ell K 0 else 1) *
    (if j < (1 : Fin 5) ∧ (1 : Fin 5) < r then ell K 1 else 1) *
    (if j < (2 : Fin 5) ∧ (2 : Fin 5) < r then ell K 2 else 1) *
    (if j < (3 : Fin 5) ∧ (3 : Fin 5) < r then ell K 3 else 1) *
    (if j < (4 : Fin 5) ∧ (4 : Fin 5) < r then ell K 4 else 1) = 1
  simp only [if_neg (hk 0), if_neg (hk 1), if_neg (hk 2), if_neg (hk 3), if_neg (hk 4), mul_one]

private theorem emptyRightOnPivot (r : Fin 5) : rightInterval K r r = 1 := by
  have hk (k : Fin 5) : ¬ (r < k ∧ k ≤ r) := fun h => (not_lt_of_ge h.2) h.1
  change (if r < (0 : Fin 5) ∧ (0 : Fin 5) ≤ r then ell K 0 else 1) *
    (if r < (1 : Fin 5) ∧ (1 : Fin 5) ≤ r then ell K 1 else 1) *
    (if r < (2 : Fin 5) ∧ (2 : Fin 5) ≤ r then ell K 2 else 1) *
    (if r < (3 : Fin 5) ∧ (3 : Fin 5) ≤ r then ell K 3 else 1) *
    (if r < (4 : Fin 5) ∧ (4 : Fin 5) ≤ r then ell K 4 else 1) = 1
  simp only [if_neg (hk 0), if_neg (hk 1), if_neg (hk 2), if_neg (hk 3), if_neg (hk 4), mul_one]

private theorem priorReadsP (r : Fin 5) (hr : r.val ≠ 0) :
    projectiveValueAt K r (priorIndex r hr) = pAt K r := by
  have h : (priorIndex r hr).castSucc < r := by
    change r.val - 1 < r.val
    omega
  simp only [projectiveValueAt, if_pos h, emptyStrictBefore K r hr, map_one, mul_one]

private theorem nextReadsQ (r : Fin 5) (hr : r.val < 4) :
    projectiveValueAt K r (nextIndex r hr) = qAt K r := by
  have h : (nextIndex r hr).castSucc = r := Fin.ext rfl
  simp only [projectiveValueAt, h, lt_irrefl, if_false, emptyRightOnPivot, map_one, mul_one]

private theorem emptyPrefix : prefixAt K (0 : Fin 5) = 1 := by
  change (1 : Cartan K) * 1 * 1 * 1 * 1 = 1
  simp only [mul_one]
private theorem emptySuffix : suffixAt K (4 : Fin 5) = 1 := by
  change (1 : Cartan K) * 1 * 1 * 1 * 1 = 1
  simp only [mul_one]

private def ambientPPre (r : Fin 5) : ResidualAmbient K :=
  if hz : r.val = 0 then
    MvPolynomial.C (oldVCoeff K (MvPolynomial.C (-((2 : K)⁻¹)))) *
      MvPolynomial.C (oldVX K)
  else MvPolynomial.X (priorIndex r hz)
private def ambientQPre (r : Fin 5) : ResidualAmbient K :=
  if hr : r.val < 4 then MvPolynomial.X (nextIndex r hr)
  else MvPolynomial.C (oldVY K)

private def baseConstant (r : Fin 5) : K →+* EAt K r :=
  (eAtCoeff K r).comp MvPolynomial.C
variable [CharZero K]

private theorem firstReadsP :
    ambientResidualRead K (0 : Fin 5)
      (MvPolynomial.C (oldVCoeff K (MvPolynomial.C (-((2 : K)⁻¹)))) *
        MvPolynomial.C (oldVX K)) = pAt K (0 : Fin 5) := by
  have hK : (-((2 : K)⁻¹)) * (-(2 : K)) = 1 := by
    rw [neg_mul_neg, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0)]
  have hR : baseConstant K 0 (-((2 : K)⁻¹)) * (-(2 : EAt K 0)) = 1 := by
    simpa only [map_mul, map_neg, map_ofNat, map_one] using congrArg (baseConstant K 0) hK
  rw [map_mul, ambientResidualRead_C, ambientResidualRead_C, oldToResidual_C, oldToResidual_X]
  change baseConstant K 0 (-((2 : K)⁻¹)) * oldXAt K 0 = _
  rw [oldXAt, emptyPrefix, map_one, mul_one, ← neg_mul, ← mul_assoc, hR, one_mul]

private theorem ambientPPre_reads (r : Fin 5) :
    ambientResidualRead K r (ambientPPre K r) = pAt K r := by
  unfold ambientPPre
  split
  · rename_i hz
    have h : r = 0 := Fin.ext hz
    subst r
    exact firstReadsP K
  · rename_i hr
    rw [ambientResidualRead_X]
    exact priorReadsP K r hr

omit [CharZero K] in
private theorem ambientQPre_reads (r : Fin 5) :
    ambientResidualRead K r (ambientQPre K r) = qAt K r := by
  unfold ambientQPre
  split
  · rename_i hr
    rw [ambientResidualRead_X]
    exact nextReadsQ K r hr
  · rename_i hr
    have h : r = 4 := Fin.ext (by have hb := r.isLt; omega)
    subst r
    rw [ambientResidualRead_C, oldToResidual_Y, oldYAt, emptySuffix, map_one, mul_one]

private def ambientPreVariable (r : Fin 5) : Bool → ResidualAmbient K
  | false => ambientPPre K r
  | true => ambientQPre K r
private def ambientPrePolynomial (r : Fin 5) : PivotPoly K →+* ResidualAmbient K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (oldVCoeff K)) (ambientPreVariable K r)

private theorem ambient_right_comp (r : Fin 5) :
    (ambientResidualRead K r).comp (ambientPrePolynomial K r) = eAtMk K r := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change ambientResidualRead K r (ambientPrePolynomial K r (MvPolynomial.C a)) =
      eAtCoeff K r a
    simp only [ambientPrePolynomial, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      ambientResidualRead_C, oldToResidual_C]
  · intro j
    cases j
    · change ambientResidualRead K r (ambientPrePolynomial K r (MvPolynomial.X false)) =
        pAt K r
      simp only [ambientPrePolynomial, MvPolynomial.eval₂Hom_X', ambientPreVariable,
        ambientPPre_reads]
    · change ambientResidualRead K r (ambientPrePolynomial K r (MvPolynomial.X true)) =
        qAt K r
      simp only [ambientPrePolynomial, MvPolynomial.eval₂Hom_X', ambientPreVariable,
        ambientQPre_reads]

theorem ambientResidual_surjective (r : Fin 5) : Function.Surjective (ambientResidualRead K r) := by
  intro z
  have hs : Function.Surjective (eAtMk K r) := Ideal.Quotient.mk_surjective
  obtain ⟨f, hf⟩ := hs z
  refine ⟨ambientPrePolynomial K r f, ?_⟩
  exact (DFunLike.congr_fun (ambient_right_comp K r) f).trans hf

def original_residual_ambient_quotient (r : Fin 5) :
    ResidualAmbient K ⧸ RingHom.ker (ambientResidualActualGamma K r) ≃+* EAt K r := by
  rw [ambientResidual_actual_dense_kernel]
  exact (ambientResidualRead K r).quotientKerEquivOfSurjective (ambientResidual_surjective K r)

#print axioms priorReadsP
#print axioms nextReadsQ
#print axioms firstReadsP
#print axioms ambientResidual_surjective
#print axioms original_residual_ambient_quotient

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
