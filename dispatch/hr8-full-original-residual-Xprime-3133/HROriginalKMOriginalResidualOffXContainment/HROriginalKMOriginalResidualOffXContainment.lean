import HROriginalKMOriginalResidualOffExtremeContainment

/-! Over X′ the first actual pivot meets every original pivot point
on their literal overlap: the original p and prefix factors survive. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffXContainment
open W4Universal UniversalResidual
open UniversalResidual.HROriginalResidualOffRecover UniversalResidual.HROriginalResidualOffFactors
open UniversalResidual.HROriginalSecondPivotSpec
open HROriginalSecondPivotBands HROriginalSecondPivotUnion
universe u
variable (K : Type u) [Field K]

theorem residualOffX_point_in_first (s : Fin 5) (y : PrimeSpectrum (EAt K s))
    (hx : oldToResidual K s (oldVX K) ∉ y.asIdeal) :
    y ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K s (slotBand s 0)) := by
  rw [offPivotX_reads, offPivotAlpha_reads] at hx
  have hp : pAt K s ∉ y.asIdeal := fun hn => hx (y.asIdeal.mul_mem_left _ hn)
  have hs : eAtCoeff K s (prefixAt K s) ∉ y.asIdeal := by
    intro hn
    exact hx (y.asIdeal.mul_mem_right _
      (y.asIdeal.neg_mem (y.asIdeal.mul_mem_left _ hn)))
  have hfac (k : Fin 5) (hk : k < s) : eAtCoeff K s (ell K k) ∉ y.asIdeal :=
    (offConditionalProduct_outside K y (eAtCoeff K s) (fun k => k < s)).mp
      (by rwa [← offPrefix_prod K s]) k hk
  rw [pivot_principal_open_reads_slots K s]
  intro j hj
  rcases (slotBand_iff s 0 j).mp hj with ⟨hjs, _⟩ | ⟨hj0, _⟩
  · have htail : eAtCoeff K s (strictBetween K j.castSucc s) ∉ y.asIdeal := by
      rw [offBetween_prod]
      apply (offConditionalProduct_outside K y (eAtCoeff K s) (fun k => j.castSucc < k ∧ k < s)).mpr
      intro k hk
      exact hfac k hk.2
    rw [projectiveValueAt, if_pos hjs, PrimeSpectrum.basicOpen_mul]
    exact ⟨hp, htail⟩
  · exact (not_lt_of_ge (Fin.zero_le _) hj0).elim

#print axioms residualOffX_point_in_first
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffXContainment
