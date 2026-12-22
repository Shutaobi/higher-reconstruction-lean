import HROriginalKMOriginalResidualOffWireReads

/-! The four old V coordinates and the five exact ordered roots
determine the lower section coordinates at an actual prime ideal. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalResidualOffWireZero
open W4Universal HROriginalResidualOffWireReads HROriginalKMFiveRootPolynomial
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private theorem residualParam_sigma (n : ℕ) :
    originalOldVParamRead K (oldUSigma K n) =
      sigmaFive (fun j => oldVCoeff K (MvPolynomial.X (some j))) n := by
  have h (j : Fin 5) :
      originalOldVParamRead K (oldURoot K j) = oldVCoeff K (MvPolynomial.X (some j)) :=
    MvPolynomial.eval₂Hom_X' ((oldVCoeff K).comp (MvPolynomial.C : K →+* Cartan K)) _ (OldUParam.root j)
  simp only [oldUSigma, sigmaFive, map_sum, map_prod, h]

private theorem residualActualBase_sigma (n : ℕ) :
    firstVBaseToOldV K (oldUSigma K n) =
      sigmaFive (fun j => oldVCoeff K (MvPolynomial.X (some j))) n := by
  simp only [oldUSigma, sigmaFive, map_sum, map_prod, firstVBase_read_root]

theorem residual_zero_reads_wire (P : PrimeSpectrum (OldVChart K))
    (hX : oldVX K ∈ P.asIdeal) (hY : oldVY K ∈ P.asIdeal)
    (hU : originalOldVU K ∈ P.asIdeal)
    (hR : ∀ j : Fin 5, oldVCoeff K (MvPolynomial.X (some j)) ∈ P.asIdeal) :
    residualWireRead K (originalWireZMark K) ∈ P.asIdeal ∧
    residualWireRead K (originalWireYMark K) ∈ P.asIdeal := by
  let f := Ideal.Quotient.mk P.asIdeal
  have hx : f (oldVX K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hX
  have hy : f (oldVY K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hY
  have hu : f (originalOldVU K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hU
  have hj (j : Fin 5) : f (oldVCoeff K (MvPolynomial.X (some j))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hR j)
  have hz : f (originalOldVZ K) = 0 := by
    rw [originalOldVZ, map_sub, map_pow, hy, hu]
    norm_num
  have hσ₁ : f (originalOldVParamRead K (oldUSigma K 1)) = 0 := by
    rw [residualParam_sigma, sigmaFive_eq1]
    simp only [map_add, hj, add_zero]
  have hσ₃ : f (originalOldVParamRead K (oldUSigma K 3)) = 0 := by
    rw [residualParam_sigma, sigmaFive_eq3]
    simp only [map_add, map_mul, hj, zero_mul, add_zero]
  have hS : f (firstVBaseToOldV K (oldUS K)) = 0 := by
    rw [oldUS, map_sub, map_mul, firstVBase_read_Z, map_sub, map_mul,
      residualActualBase_sigma, residualActualBase_sigma, sigmaFive_eq1, sigmaFive_eq3]
    simp only [map_add, map_mul, hj, zero_mul, add_zero, sub_zero]
  have hG : f (originalOldVG K) = 0 := by
    simp only [originalOldVG, map_sub, map_add, map_mul, map_pow, hu, hz, zero_mul,
      hσ₁, hσ₃, add_zero, mul_zero, sub_zero]
  rw [residualWire_Z_read, residualWire_Y_read]
  refine ⟨Ideal.Quotient.eq_zero_iff_mem.mp hz, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change f (originalOldVB K + firstVBaseToOldV K (oldUS K)) = 0
  simp only [originalOldVB, map_add, map_sub, map_mul, hx, hG, hS, mul_zero, sub_zero, add_zero]

#print axioms residual_zero_reads_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalResidualOffWireZero
