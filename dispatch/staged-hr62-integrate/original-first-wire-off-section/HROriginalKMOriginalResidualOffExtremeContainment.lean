import HROriginalKMOriginalResidualOffContainment

/-! The exact open-cover step used by both extremal pivots. Its
finite-cover witness and overlap two legs are the original v atlas. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffExtremeContainment

open W4Universal UniversalResidual UniversalResidual.HROriginalSecondPivotSpec
open HROriginalSecondPivotBands HROriginalSecondVAtlasPairs HROriginalSecondVAtlasGlue
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem residualExtreme_preimage_in_named_pivot (a : OldVChart K) (r : Fin 5)
    (reads : ∀ (s : Fin 5) (y : PrimeSpectrum (EAt K s)),
      oldToResidual K s a ∉ y.asIdeal →
        y ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K s (slotBand s r))) :
    (vOriginalToOld K).base ⁻¹' Set.range (exactPrincipalSpec a).base ⊆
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
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (OldVChart K))) := by
    rw [hold, ← exactPrincipalSpec_range a]
    exact hx
  change oldToResidual K s a ∉ y.asIdeal at hp
  have hpair : y ∈ Set.range (vAtlasF K s r).base := by
    have he : Set.range (vAtlasF K s r).base =
        (PrimeSpectrum.basicOpen (pivotSwitchDenominator K s (slotBand s r)) : Set (PrimeSpectrum (EAt K s))) :=
      PrimeSpectrum.localization_away_comap_range (SwitchedPivot K s (slotBand s r))
        (pivotSwitchDenominator K s (slotBand s r))
    rw [he]
    exact reads s y hp
  obtain ⟨w, hw⟩ := hpair
  refine ⟨(vAtlasT K s r ≫ vAtlasF K r s).base w, ?_⟩
  calc
    _ = ((vAtlasT K s r ≫ vAtlasF K r s) ≫ vOriginalIncl K r).base w := rfl
    _ = (vAtlasF K s r ≫ vOriginalIncl K s).base w :=
      congrArg (fun f => f.base w) (vOriginalPairPullback K s r).w.symm
    _ = (vOriginalIncl K s).base ((vAtlasF K s r).base w) := rfl
    _ = x := (congrArg (fun z => (vOriginalIncl K s).base z) hw).trans hy

#print axioms residualExtreme_preimage_in_named_pivot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualOffExtremeContainment
