import HigherReconstruction.DiagonalAngularRealTwoAerialLiteralL1

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open Set MeasureTheory

/-- Horizontal reflection on the ambient pair, with no change to the
positivity coordinate or the fixed anchor of the two-aerial chart. -/
def flipX : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)

theorem slot_pair_reflect (q : Chart ℝ 1 0) :
    (reflect q (axes 0), reflect q (axes 1)) = flipX (q (axes 0), q (axes 1)) := by
  have h : axes (1 : Fin 2) ≠ axes 0 :=
    fun e => (by decide : (1 : Fin 2) ≠ 0) (axes.injective e)
  have hx : reflect q (axes 0) = -q (axes 0) := if_pos rfl
  have hy : reflect q (axes 1) = q (axes 1) := if_neg h
  change (reflect q (axes 0), reflect q (axes 1)) = (-q (axes 0), q (axes 1))
  rw [hx, hy]

theorem flipX_literal_preimage : flipX ⁻¹' literalDomain = literalDomain := by
  ext p
  change (0 < p.2 ∧ (-p.1, p.2) ≠ (0, 1)) ↔ (0 < p.2 ∧ p ≠ (0, 1))
  constructor
  · rintro ⟨hy, hnot⟩
    refine ⟨hy, ?_⟩
    intro e
    rw [e] at hnot
    exact hnot (by simp)
  · rintro ⟨hy, hnot⟩
    refine ⟨hy, ?_⟩
    intro e
    have hx : -p.1 = 0 := congrArg Prod.fst e
    have hy' : p.2 = 1 := congrArg Prod.snd e
    exact hnot (Prod.ext (neg_eq_zero.mp hx) hy')

private theorem flipX_preserves_planarVolume : MeasurePreserving flipX planarVolume planarVolume := by
  have hid : MeasurePreserving (id : ℝ → ℝ) volume volume :=
    MeasurePreserving.id volume
  change MeasurePreserving (Prod.map (fun x : ℝ => -x) id)
    ((volume : MeasureTheory.Measure ℝ).prod volume) ((volume : MeasureTheory.Measure ℝ).prod volume)
  exact (MeasureTheory.Measure.measurePreserving_neg (volume : MeasureTheory.Measure ℝ)).prod hid

theorem flipX_preserves_literal_restriction :
    MeasurePreserving flipX (planarVolume.restrict literalDomain)
      (planarVolume.restrict literalDomain) := by
  simpa only [flipX_literal_preimage] using
    flipX_preserves_planarVolume.restrict_preimage_emb flipX.measurableEmbedding literalDomain

private theorem densityOnPairs_flipX (p : ℝ × ℝ) :
    densityOnPairs (flipX p) = -densityOnPairs p :=
  density_reflect p.1 p.2

/-- The left conjunct is the separately checked absolute convergence.
The right conjunct is the value of the ordinary ambient set integral. -/
theorem literal_density_set_integral_zero :
    IntegrableOn densityOnPairs literalDomain planarVolume ∧
      (∫ p in literalDomain, densityOnPairs p ∂planarVolume) = 0 := by
  refine ⟨literal_density_integrableOn, ?_⟩
  have h := flipX_preserves_literal_restriction.integral_comp' densityOnPairs
  simp only [densityOnPairs_flipX, integral_neg] at h
  change (∫ p, densityOnPairs p ∂(planarVolume.restrict literalDomain)) = 0
  linarith only [h]

theorem literal_indicator_ambient_zero :
    Integrable chartDensity planarVolume ∧
      (∫ p, chartDensity p ∂planarVolume) = 0 := by
  refine ⟨chartDensity_integrable, ?_⟩
  rw [chartDensity, integral_indicator literalDomain_measurable]
  exact literal_density_set_integral_zero.2

#print axioms slot_pair_reflect
#print axioms flipX_literal_preimage
#print axioms flipX_preserves_literal_restriction
#print axioms literal_density_set_integral_zero
#print axioms literal_indicator_ambient_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
