import HROriginalKMOriginalResidualOffExtremeContainment

/-! Over the original D(Y′) the final pivot is reached from every
actual original pivot via the literal ordered overlap. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffYContainment
open W4Universal UniversalResidual
open UniversalResidual.HROriginalResidualOffRecover UniversalResidual.HROriginalResidualOffFactors
open UniversalResidual.HROriginalSecondPivotSpec
open HROriginalSecondPivotBands HROriginalSecondPivotUnion
universe u
variable (K : Type u) [Field K]

theorem residualOffY_point_in_last (s : Fin 5) (y : PrimeSpectrum (EAt K s))
    (hy : oldToResidual K s (oldVY K) ∉ y.asIdeal) :
    y ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K s (slotBand s 4)) := by
  have hprod : qAt K s * eAtCoeff K s (suffixAt K s) ∉ y.asIdeal := by
    simpa only [offPivotY_reads, offPivotBeta_reads] using hy
  have hq : qAt K s ∉ y.asIdeal := fun hn => hprod (y.asIdeal.mul_mem_right _ hn)
  have hs : eAtCoeff K s (suffixAt K s) ∉ y.asIdeal := fun hn => hprod (y.asIdeal.mul_mem_left _ hn)
  have hfac (k : Fin 5) (hk : s < k) : eAtCoeff K s (ell K k) ∉ y.asIdeal :=
    (offConditionalProduct_outside K y (eAtCoeff K s) (fun k => s < k)).mp
      (by rwa [← offSuffix_prod K s]) k hk
  rw [pivot_principal_open_reads_slots K s]
  intro j hj
  rcases (slotBand_iff s 4 j).mp hj with ⟨_, hj4⟩ | ⟨_, hjs⟩
  · have hlast : ∀ i : Fin 4, i.castSucc < (4 : Fin 5) := by decide
    exact (not_le_of_gt (hlast j) hj4).elim
  · have hpref : eAtCoeff K s (rightInterval K s j.castSucc) ∉ y.asIdeal := by
      rw [offRightInterval_prod]
      apply (offConditionalProduct_outside K y (eAtCoeff K s) (fun k => s < k ∧ k ≤ j.castSucc)).mpr
      intro k hk
      exact hfac k hk.1
    rw [projectiveValueAt, if_neg hjs, PrimeSpectrum.basicOpen_mul]
    exact ⟨hq, hpref⟩

#print axioms residualOffY_point_in_last
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffYContainment
