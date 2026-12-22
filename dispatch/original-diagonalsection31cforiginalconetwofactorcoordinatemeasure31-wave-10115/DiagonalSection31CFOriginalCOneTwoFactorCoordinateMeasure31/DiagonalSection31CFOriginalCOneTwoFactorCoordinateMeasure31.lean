import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoOneEdgeFactor31
import HigherReconstruction.DiagonalSection31ActualRealChartDomain31
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact one-dimensional measure of the original CF factor shared
by the two open C⁺₁,₂ facets. Evaluation is at the only original slot,
`Sum.inr 0`, and the A.8 product Lebesgue measure has no other scale.
This does not assert an ambient Lebesgue measure on the compact face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open MeasureTheory
attribute [local instance] cf31OriginalFactorMeasurableSpace31

private def cf31COneTwoUniqueFactorSlot31 : Unique (Slot 0 1) where
  default := (.inr 0)
  uniq e := by
    cases e with
    | inl p => exact Fin.elim0 p.1
    | inr j => exact congrArg Sum.inr (Subsingleton.elim j (0:Fin 1))

private theorem cf31COneTwoFactorDomain_univ31 :
    actualRealChartDomain31 0 1 = Set.univ := by
  ext y
  constructor
  · intro _
    exact Set.mem_univ _
  · intro _
    change (∀ i : Fin 1, 0 < (aerial y i).2) ∧
      Function.Injective (aerial y) ∧ StrictMono (fun j : Fin 1 => y (.inr j))
    refine ⟨?_,?_,?_⟩
    · intro i
      have hi : i = (0:Fin 1) := Subsingleton.elim _ _
      rw [hi]
      exact zero_lt_one
    · intro i j _
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      apply Fin.ext
      omega
    · intro i j e
      exact ((ne_of_lt e) (Subsingleton.elim _ _)).elim

def cf31COneTwoFactorCoordinate31 (x : cf31COneTwoOneEdgeFactor31.X (K:=ℝ)) : ℝ :=
  x.val cf31COneTwoFactorSlot31

/-- The actual original singleton chart measure pushes to ordinary dχ,
including the original chart-domain restriction. -/
theorem cf31COneTwoFactorCoordinate_preserving31 :
    MeasurePreserving cf31COneTwoFactorCoordinate31
      (cf31OriginalFactorVolume31 cf31COneTwoOneEdgeFactor31) volume := by
  letI : Unique (Slot 0 1) := cf31COneTwoUniqueFactorSlot31
  let U := actualRealChartDomain31 0 1
  let ν := actualRealSlotVolume31 0 1
  let hU : MeasurableSet U := actualRealChartDomain_measurable31 0 1
  let E := MeasurableEquiv.funUnique (Slot 0 1) ℝ
  let h₀ : MeasurePreserving (Subtype.val : U → Chart ℝ 0 1)
      (actualRealChartVolume31 0 1) ν := by
    refine ⟨(MeasurableEmbedding.subtype_coe hU).measurable,?_⟩
    exact (map_comap_subtype_coe hU ν).trans (by
      change ν.restrict (actualRealChartDomain31 0 1) = ν
      rw [cf31COneTwoFactorDomain_univ31,Measure.restrict_univ])
  have h₁ : MeasurePreserving E ν volume :=
    measurePreserving_funUnique (volume : MeasureTheory.Measure ℝ) (Slot 0 1)
  exact h₁.comp h₀

private theorem cf31COneTwoFactorCoordinate_embedding31 :
    MeasurableEmbedding cf31COneTwoFactorCoordinate31 := by
  letI : Unique (Slot 0 1) := cf31COneTwoUniqueFactorSlot31
  let U := actualRealChartDomain31 0 1
  let hU : MeasurableSet U := actualRealChartDomain_measurable31 0 1
  exact (MeasurableEquiv.funUnique (Slot 0 1) ℝ).measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe hU)

/-- Read of the same normalized density in the real coordinate.
The normalising 2π is applied only to the one original edge. -/
theorem cf31COneTwoFactorCoordinate_integral31 :
    (∫ x, cf31COneTwoOneEdgeNormalized31 x
      ∂(cf31OriginalFactorVolume31 cf31COneTwoOneEdgeFactor31)) =
    ∫ χ : ℝ, (2/(1+χ^2))/(2*Real.pi) := by
  let f (χ : ℝ) := (2/(1+χ^2))/(2*Real.pi)
  calc
    _ = ∫ x, f (cf31COneTwoFactorCoordinate31 x)
      ∂(cf31OriginalFactorVolume31 cf31COneTwoOneEdgeFactor31) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          congrArg (fun y : ℝ => y/(2*Real.pi)) (cf31COneTwoOneEdgeFactor_density31 x)
    _ = _ := cf31COneTwoFactorCoordinate_preserving31.integral_comp
      cf31COneTwoFactorCoordinate_embedding31 f

#print axioms cf31COneTwoFactorCoordinate_preserving31
#print axioms cf31COneTwoFactorCoordinate_integral31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
