import HROriginalKMOriginalResidualOffFactors
import HROriginalKMSecondVAtlasGlue
import HROriginalKMPrincipalRingScheme

/-! Over the off-pivot principal open every point of the actual
original five-chart v atlas belongs to the chosen pivot. The
transport passes through the existing literal ordered pair open. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffContainment

open W4Universal UniversalResidual
open UniversalResidual.HROriginalResidualOffRecover UniversalResidual.HROriginalResidualOffSection
open UniversalResidual.HROriginalResidualOffFactors UniversalResidual.HROriginalSecondPivotSpec
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondVAtlasPairs HROriginalSecondVAtlasGlue
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

theorem residualOff_point_in_pair (s r : Fin 5) (y : PrimeSpectrum (EAt K s))
    (hy : oldToResidual K s (offPivotOtherDen K r) ∉ y.asIdeal) :
    y ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K s (slotBand s r)) := by
  rw [pivot_principal_open_reads_slots K s]
  intro j hj
  have hs : s ≠ r := by
    intro h
    subst r
    rw [slotBand_self] at hj
    exact Finset.notMem_empty j hj
  have hfactor (k : Fin 5) (hk : k ≠ r) : eAtCoeff K s (ell K k) ∉ y.asIdeal := by
    have hn := offOtherDen_excludes_factors K y (oldToResidual K s) r hy k hk
    rwa [oldToResidual_C] at hn
  have hp : pAt K s ∉ y.asIdeal := by
    intro hn
    apply hfactor s hs
    rw [← universal_residual_pq K s]
    exact y.asIdeal.mul_mem_right _ hn
  have hq : qAt K s ∉ y.asIdeal := by
    intro hn
    apply hfactor s hs
    rw [← universal_residual_pq K s]
    exact y.asIdeal.mul_mem_left _ hn
  rcases (slotBand_iff s r j).mp hj with ⟨hjs, hjr⟩ | ⟨hjr, hjs⟩
  · have htail : eAtCoeff K s (strictBetween K j.castSucc s) ∉ y.asIdeal := by
      rw [offBetween_prod]
      apply (offConditionalProduct_outside K y (eAtCoeff K s) (fun k => j.castSucc < k ∧ k < s)).mpr
      intro k hk
      apply hfactor k
      intro he
      exact hjr (he ▸ hk.1)
    rw [projectiveValueAt, if_pos hjs, PrimeSpectrum.basicOpen_mul]
    exact ⟨hp, htail⟩
  · have hpref : eAtCoeff K s (rightInterval K s j.castSucc) ∉ y.asIdeal := by
      rw [offRightInterval_prod]
      apply (offConditionalProduct_outside K y (eAtCoeff K s) (fun k => s < k ∧ k ≤ j.castSucc)).mpr
      intro k hk
      apply hfactor k
      intro he
      exact (not_le_of_gt hjr) (he ▸ hk.2)
    rw [projectiveValueAt, if_neg hjs, PrimeSpectrum.basicOpen_mul]
    exact ⟨hq, hpref⟩

variable [CharZero K]

theorem residualOff_preimage_in_named_pivot (r : Fin 5) :
    (vOriginalToOld K).base ⁻¹' Set.range (exactPrincipalSpec (offPivotOtherDen K r)).base ⊆
      Set.range (vOriginalIncl K r).base := by
  intro x hx
  obtain ⟨s, y, hy⟩ := vOriginalCover K x
  have hold : (pivotToV K s).base y = (vOriginalToOld K).base x := by
    calc
      _ = (vOriginalIncl K s ≫ vOriginalToOld K).base y :=
        congrArg (fun f => f.base y) (vOriginalToOld_reads K s).symm
      _ = (vOriginalToOld K).base ((vOriginalIncl K s).base y) := rfl
      _ = _ := congrArg (fun z : vOriginalGlued K => (vOriginalToOld K).base z) hy
  have hp : (pivotToV K s).base y ∈
      (PrimeSpectrum.basicOpen (offPivotOtherDen K r) : Set (PrimeSpectrum (OldVChart K))) := by
    rw [hold, ← exactPrincipalSpec_range (offPivotOtherDen K r)]
    exact hx
  change oldToResidual K s (offPivotOtherDen K r) ∉ y.asIdeal at hp
  have hpair : y ∈ Set.range (vAtlasF K s r).base := by
    have he : Set.range (vAtlasF K s r).base =
        (PrimeSpectrum.basicOpen (pivotSwitchDenominator K s (slotBand s r)) : Set (PrimeSpectrum (EAt K s))) :=
      PrimeSpectrum.localization_away_comap_range (SwitchedPivot K s (slotBand s r))
        (pivotSwitchDenominator K s (slotBand s r))
    rw [he]
    exact residualOff_point_in_pair K s r y hp
  obtain ⟨w, hw⟩ := hpair
  refine ⟨(vAtlasT K s r ≫ vAtlasF K r s).base w, ?_⟩
  calc
    _ = ((vAtlasT K s r ≫ vAtlasF K r s) ≫ vOriginalIncl K r).base w := rfl
    _ = (vAtlasF K s r ≫ vOriginalIncl K s).base w :=
      congrArg (fun f => f.base w) (vOriginalPairPullback K s r).w.symm
    _ = (vOriginalIncl K s).base ((vAtlasF K s r).base w) := rfl
    _ = x := (congrArg (fun z => (vOriginalIncl K s).base z) hw).trans hy

#print axioms residualOff_point_in_pair
#print axioms residualOff_preimage_in_named_pivot

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffContainment
