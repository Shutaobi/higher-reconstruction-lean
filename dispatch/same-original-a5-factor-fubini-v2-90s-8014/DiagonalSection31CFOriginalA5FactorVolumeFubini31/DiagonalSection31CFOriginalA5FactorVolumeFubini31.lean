import HigherReconstruction.DiagonalAngularFaceParametricProduct
import HigherReconstruction.DiagonalSection31ActualRealStarAnalytic31
import HigherReconstruction.DiagonalSection31ActualRealChartDomain31
import Mathlib.MeasureTheory.Integral.Prod

/-! The real product measure of the two actual type-(a) factor charts.
Every positive-aerial factor uses the original CF chart measure;
the two-ground factor is the one-point case, with mass one.
This gives Fubini in the product parameter coordinates. It does not
supply a compact face parametrization, pullback, or orientation. -/
noncomputable section

namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open MeasureTheory

def cf31OriginalFactorMeasurableSpace31 {a m : ℕ} (B : Factor a m) :
    MeasurableSpace (B.X (K := ℝ)) := by
  cases B with
  | ground => exact (inferInstance : MeasurableSpace PUnit)
  | graph _ => exact (inferInstance : MeasurableSpace (OpenChart ℝ _ _))

attribute [local instance] cf31OriginalFactorMeasurableSpace31

def cf31OriginalFactorVolume31 {a m : ℕ} (B : Factor a m) :
    MeasureTheory.Measure (B.X (K := ℝ)) := by
  cases B with
  | ground => exact MeasureTheory.Measure.dirac (PUnit.unit : PUnit)
  | graph _ => exact actualRealChartVolume31 _ _

private theorem cf31SigmaFinite_comapEmbedding31
    {P E : Type*} [MeasurableSpace P] [MeasurableSpace E]
    (j : P → E) (hj : MeasurableEmbedding j) (ν : MeasureTheory.Measure E) [SigmaFinite ν] :
    SigmaFinite (ν.comap j) := by
  let S : ℕ → Set P := fun n => j ⁻¹' spanningSets ν n
  have hsp : (⋃ n, S n) = Set.univ := by
    change (⋃ n : ℕ, j ⁻¹' spanningSets ν n) = Set.univ
    simp only [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]
  refine ⟨⟨⟨S, fun _ => Set.mem_univ _, ?_, hsp⟩⟩⟩
  intro n
  have hs : MeasurableSet (S n) := hj.measurable (measurableSet_spanningSets ν n)
  rw [MeasureTheory.Measure.comap_apply j hj.injective (fun s hs' => hj.measurableSet_image.2 hs') ν hs]
  exact (measure_mono (Set.image_preimage_subset j (spanningSets ν n))).trans_lt
    (measure_spanningSets_lt_top ν n)

private theorem cf31ActualRealOpenChartVolume_sigmaFinite31 (b m : ℕ) :
    SigmaFinite (actualRealChartVolume31 b m) := by
  letI : SigmaFinite (actualRealSlotVolume31 b m) := by
    unfold actualRealSlotVolume31
    infer_instance
  have hj : MeasurableEmbedding (Subtype.val : OpenChart ℝ b m → Chart ℝ b m) :=
    MeasurableEmbedding.subtype_coe (actualRealChartDomain_measurable31 b m)
  exact cf31SigmaFinite_comapEmbedding31 _ hj (actualRealSlotVolume31 b m)

theorem cf31OriginalFactorVolume_sigmaFinite31 {a m : ℕ} (B : Factor a m) :
    SigmaFinite (cf31OriginalFactorVolume31 B) := by
  cases B with
  | ground =>
    change SigmaFinite (MeasureTheory.Measure.dirac (PUnit.unit : PUnit))
    infer_instance
  | graph _ => exact cf31ActualRealOpenChartVolume_sigmaFinite31 _ _

theorem cf31OriginalFactorVolume_integral31 {a m : ℕ} (B : Factor a m)
    (f : B.X (K := ℝ) → ℝ) :
    (∫ x, f x ∂(cf31OriginalFactorVolume31 B)) = B.integral actualRealAnalytic31 f := by
  cases B with
  | ground =>
    exact integral_dirac (show PUnit → ℝ from f) (PUnit.unit : PUnit)
  | graph _ => rfl

theorem cf31OriginalFactorVolume_fubini31 {a m a' m' : ℕ}
    (S : Factor a m) (T : Factor a' m') (f : S.X (K := ℝ) → ℝ)
    (g : T.X (K := ℝ) → ℝ) :
    (∫ p, f p.1 * g p.2 ∂((cf31OriginalFactorVolume31 S).prod (cf31OriginalFactorVolume31 T))) =
      S.integral actualRealAnalytic31 f * T.integral actualRealAnalytic31 g := by
  letI := cf31OriginalFactorVolume_sigmaFinite31 S
  letI := cf31OriginalFactorVolume_sigmaFinite31 T
  exact (MeasureTheory.integral_prod_mul f g).trans
    (congrArg₂ (fun x y : ℝ => x * y)
      (cf31OriginalFactorVolume_integral31 S f) (cf31OriginalFactorVolume_integral31 T g))

#print axioms cf31OriginalFactorVolume_sigmaFinite31
#print axioms cf31OriginalFactorVolume_integral31
#print axioms cf31OriginalFactorVolume_fubini31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
