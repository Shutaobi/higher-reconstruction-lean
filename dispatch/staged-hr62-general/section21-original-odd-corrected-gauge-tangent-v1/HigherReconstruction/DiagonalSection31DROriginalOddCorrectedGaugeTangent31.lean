import HigherReconstruction.DiagonalSection31DROriginalOddRelativePathLinear31
import HigherReconstruction.OddRoofGaugeTri

/-! The actual assembled corrected operator minus the identity only
uses earlier words in the original length/exterior-order filtration.
This proves its unary tangent condition without recovering it as an
expansion or using normalizedness of its cogenerator read. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog
open Gauge Finset

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

private theorem actualOddRelativePathAt_sub_earlier31 (q : ℕ) (t : k) (w : List (E P)) :
    let D : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    pathAt D q t (word w) - word w ∈ Supported k (Earlier (order P) w) := by
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  let S : Submodule k (W P) := Supported k (Earlier (order P) w)
  let x : W P := word w
  change pathAt D q t x - x ∈ S
  have ht : Triangular D (order P) := actualOddRelativeGaugeDeviationTriangular31 P f hf
  have hstep : ∀ {y : W P}, y ∈ S → D y ∈ S := by
    intro y hy
    exact earlier_step ht hy
  have hstart : D x ∈ S := earlier_start ht w
  have hzero : (binomial k 0).eval t • (D^0) x = x := by
    rw [pow_zero,Module.End.one_apply]
    simp [HigherReconstruction.ContactFormal.BarLog.binomial,falling]
  have htail : pathAt D q t x - x =
      ∑ i ∈ range q, (binomial k (i+1)).eval t • (D^(i+1)) x := by
    simp only [pathAt,LinearMap.sum_apply,LinearMap.smul_apply]
    rw [Finset.sum_range_succ',hzero]
    abel
  rw [htail]
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  rw [pow_succ,Module.End.mul_apply]
  exact power_stable hstep hstart i

theorem actualOddCorrectedGaugeDeviation_earlier31 (w : List (E P)) :
    (actualOddCorrectedGauge31 P f hf - 1) (word w) ∈ Supported k (Earlier (order P) w) := by
  let A : Module.End k (W P) := deviation f
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  let S : Submodule k (W P) := Supported k (Earlier (order P) w)
  let C := actualOddRelativeBarPath31 P f hf (2:k)⁻¹
  let Γ := actualOddCorrectedGauge31 P f hf
  let x : W P := word w
  let q := actualOddRelativePathBound31 P f hf x
  change (Γ-1) x ∈ S
  have acut : C x = pathAt D q (2:k)⁻¹ x :=
    actualOddRelativeBarPath_at_cut31 P f hf (2:k)⁻¹ x q le_rfl
  have hc : C x - x ∈ S := by
    rw [acut]
    exact actualOddRelativePathAt_sub_earlier31 P f hf q (2:k)⁻¹ w
  have ha : A x ∈ S := earlier_start (triangle P hf) w
  have gStable {y : W P} (hy : y ∈ S) : expand f y ∈ S := by
    have hz : A y + y ∈ S := S.add_mem (earlier_step (triangle P hf) hy) hy
    change (expand f y - y) + y ∈ S at hz
    rw [sub_add_cancel] at hz
    exact hz
  have hform : (Γ-1) x = expand f (C x - x) + A x := by
    change expand f (C x) - x = expand f (C x - x) + (expand f x - x)
    rw [map_sub]
    abel
  rw [hform]
  exact S.add_mem (gStable hc) ha

theorem actualOddCorrectedGaugeDeviationTriangular31 :
    Triangular (actualOddCorrectedGauge31 P f hf - 1) (order P) := by
  intro w v hw
  have hr := actualOddCorrectedGaugeDeviation_earlier31 P f hf v
  exact (Finsupp.mem_supported k _).mp hr
    (show FreeMonoid.ofList w ∈ ((actualOddCorrectedGauge31 P f hf - 1) (word v)).support
      from Finsupp.mem_support_iff.mpr hw)

theorem actualOddCorrectedGauge_read_tangent31 (a b : E P)
    (hn : Characteristic.read (actualOddCorrectedGauge31 P f hf) [a] b -
      Finsupp.single a (1:k) b ≠ 0) : order P a < order P b := by
  let Γ := actualOddCorrectedGauge31 P f hf
  have hg : coeff [b] (Γ (word [a])) = Characteristic.read Γ [a] b :=
    (corestrict_coeff b _).symm
  have hw : coeff (k:=k) [b] (word [a]) = Finsupp.single a 1 b := by
    rw [← corestrict_coeff,corestrict_word]
  have hd : coeff [b] ((Γ-1) (word [a])) ≠ 0 := by
    change coeff [b] (Γ (word [a]) - word [a]) ≠ 0
    rw [map_sub,hg,hw]
    exact hn
  have hd' : ((Γ-1) (word [a])) (FreeMonoid.ofList [b]) ≠ 0 := by
    simpa only [coeff_eval] using hd
  have h := actualOddCorrectedGaugeDeviationTriangular31 P f hf [b] [a] hd'
  have he : [b].length < [a].length ∨ [b].length = [a].length ∧
      exteriorTotal (order P) [a] < exteriorTotal (order P) [b] := h
  simpa [exteriorTotal] using he

theorem actualOddCorrectedGaugeDeviationNilpotent31 :
    LocallyNilpotent (actualOddCorrectedGauge31 P f hf - 1) :=
  triangular_locally_nilpotent _ (order P) (Fintype.card I) (order_cap P)
    (actualOddCorrectedGaugeDeviationTriangular31 P f hf)

#print axioms actualOddCorrectedGaugeDeviationTriangular31
#print axioms actualOddCorrectedGauge_read_tangent31
#print axioms actualOddCorrectedGaugeDeviationNilpotent31
end HigherReconstruction.OddRoof.Taylor.Prism
end
