import HigherReconstruction.DiagonalSection31CFOriginalDoubledClosurePhase31

/-! Forgetting on the exact doubled range-closure: the old coordinate
extension is just restriction of retained labelled directions and ratios.
This proves no smooth atlas or boundary derivative assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

variable {b m c n : ℕ}

theorem cf31DoubleOpenCoordinates_restrict_continuous31
    (σ : CFDoubleLabels31 c n → CFDoubleLabels31 b m) (hσ : Function.Injective σ) :
    Continuous (cf31DoubleOpenCoordinates_restrict σ hσ) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro p
    exact (continuous_apply (cf31DoubleOpenPairMap σ hσ p)).comp continuous_fst
  · apply continuous_pi
    intro p
    apply continuous_pi
    intro q
    exact (continuous_apply (cf31DoubleOpenPairMap σ hσ q)).comp
      ((continuous_apply (cf31DoubleOpenPairMap σ hσ p)).comp continuous_snd)

theorem cf31DoubleOpenCoordinates_restrict_closure31
    (σ : CFDoubleLabels31 c n → CFDoubleLabels31 b m) (hσ : Function.Injective σ)
    (F : CFConfPlus31 ℝ b m → CFConfPlus31 ℝ c n)
    (read : ∀ U, cf31DoubleOpenCoordinates (F U) =
      cf31DoubleOpenCoordinates_restrict σ hσ (cf31DoubleOpenCoordinates U)) :
    Set.MapsTo (cf31DoubleOpenCoordinates_restrict σ hσ)
      (cf31OriginalOrderedDoubledClosure b m) (cf31OriginalOrderedDoubledClosure c n) := by
  let f := cf31DoubleOpenCoordinates_restrict σ hσ
  have hc : IsClosed (f ⁻¹' cf31OriginalOrderedDoubledClosure c n) := by
    apply IsClosed.preimage (cf31DoubleOpenCoordinates_restrict_continuous31 σ hσ)
    exact isClosed_closure
  have hi : Set.range (cf31DoubleOpenCoordinates (b:=b) (m:=m)) ⊆
      f ⁻¹' cf31OriginalOrderedDoubledClosure c n := by
    rintro _ ⟨U, rfl⟩
    change cf31DoubleOpenCoordinates_restrict σ hσ (cf31DoubleOpenCoordinates U) ∈
      cf31OriginalOrderedDoubledClosure c n
    rw [← read U]
    exact (cf31OriginalDoubledInteriorPoint (F U)).property
  exact closure_minimal hi hc

/-- A continuous map of the actual ordered doubled closures whose restriction
to the dense open raw configurations is the given retained-label projection. -/
def cf31DoubleClosedForget
    (σ : CFDoubleLabels31 c n → CFDoubleLabels31 b m) (hσ : Function.Injective σ)
    (F : CFConfPlus31 ℝ b m → CFConfPlus31 ℝ c n)
    (read : ∀ U, cf31DoubleOpenCoordinates (F U) =
      cf31DoubleOpenCoordinates_restrict σ hσ (cf31DoubleOpenCoordinates U)) :
    cf31OriginalOrderedDoubledClosure b m → cf31OriginalOrderedDoubledClosure c n :=
  fun x => ⟨cf31DoubleOpenCoordinates_restrict σ hσ x.val,
    cf31DoubleOpenCoordinates_restrict_closure31 σ hσ F read x.property⟩

theorem cf31DoubleClosedForget_continuous31
    (σ : CFDoubleLabels31 c n → CFDoubleLabels31 b m) (hσ : Function.Injective σ)
    (F : CFConfPlus31 ℝ b m → CFConfPlus31 ℝ c n)
    (read : ∀ U, cf31DoubleOpenCoordinates (F U) =
      cf31DoubleOpenCoordinates_restrict σ hσ (cf31DoubleOpenCoordinates U)) :
    Continuous (cf31DoubleClosedForget σ hσ F read) := by
  apply continuous_induced_rng.mpr
  exact (cf31DoubleOpenCoordinates_restrict_continuous31 σ hσ).comp continuous_subtype_val

theorem cf31DoubleClosedForget_onInterior31
    (σ : CFDoubleLabels31 c n → CFDoubleLabels31 b m) (hσ : Function.Injective σ)
    (F : CFConfPlus31 ℝ b m → CFConfPlus31 ℝ c n)
    (read : ∀ U, cf31DoubleOpenCoordinates (F U) =
      cf31DoubleOpenCoordinates_restrict σ hσ (cf31DoubleOpenCoordinates U))
    (U : CFConfPlus31 ℝ b m) :
    cf31DoubleClosedForget σ hσ F read (cf31OriginalDoubledInteriorPoint U) =
      cf31OriginalDoubledInteriorPoint (F U) :=
  Subtype.ext (read U).symm

#print axioms cf31DoubleOpenCoordinates_restrict_continuous31
#print axioms cf31DoubleOpenCoordinates_restrict_closure31
#print axioms cf31DoubleClosedForget_continuous31
#print axioms cf31DoubleClosedForget_onInterior31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
