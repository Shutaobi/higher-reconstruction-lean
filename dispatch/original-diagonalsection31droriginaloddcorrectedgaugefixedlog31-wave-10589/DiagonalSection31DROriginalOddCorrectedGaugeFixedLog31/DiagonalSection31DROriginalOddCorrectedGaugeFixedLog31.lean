import HigherReconstruction.DiagonalSection31DROriginalOddAssembledCorrectedGaugeCoalgebra31
import HigherReconstruction.DiagonalSection31DROriginalOddCorrectedGaugeTangent31
import HigherReconstruction.OddRoofWeight
import HigherReconstruction.ContactBarLogAssemble

/-! Fixedness is read in the original Laurent coordinates for the
actual corrected gauge and its actual local logarithm. No assumption
that the adjusted Taylor read is itself a special Laurent lift. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.BarLog
open Finset

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

private theorem actualOddCorestrict_period31 (x : W P) :
    corestrict (actualOddPeriodFlip31 P x) = push id chargeQ (corestrict x) := by
  apply Finsupp.ext
  intro b
  rw [corestrict_coeff,push_sign,corestrict_coeff]
  change coeff [b] (parity (chargeQ : E P → ℤ) x) = koszulSign k b.2 * coeff [b] x
  have hdeg : degree (chargeQ : E P → ℤ) [b] = b.2 := by simp [degree,chargeQ]
  simpa only [hdeg,smul_eq_mul] using (coeff_parity (chargeQ : E P → ℤ) [b] x)

private theorem actualOddRead_fixed_of_periodCommute31 (D : Module.End k (W P))
    (h : Commute (actualOddPeriodFlip31 P).toLinearMap D) :
    Fixed (Characteristic.read D) := by
  apply (fixed_iff (Characteristic.read D)).mpr
  intro w
  let s := actualOddPeriodFlip31 P
  have hword : s (word w) = koszulSign k (degree chargeQ w) • word w :=
    parity_word (chargeQ : E P → ℤ) w
  have hc : s (D (word w)) = D (s (word w)) := LinearMap.congr_fun h.eq (word w)
  change push id chargeQ (corestrict (D (word w))) =
    koszulSign k (degree chargeQ w) • corestrict (D (word w))
  rw [← actualOddCorestrict_period31 P (D (word w)),hc,hword,map_smul,map_smul]

variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (R : Palette k J) (N : Graph.Network P) (Y : Graph.Network R)
variable {F : List (E P) → Letters k (E R)}
variable (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
variable (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

private theorem actualSelectedOddCorrectedGauge_periodCommute31 :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    Commute (actualOddPeriodFlip31 P).toLinearMap (actualOddCorrectedGauge31 P G hG) := by
  let L := a.odd.toStrict
  let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
  let hG : GaugeData P G := (adjustment P R N Y a strict).1
  let Γ := actualOddCorrectedGauge31 P G hG
  let s := actualOddPeriodFlip31 P
  change s.toLinearMap * Γ = Γ * s.toLinearMap
  apply LinearMap.ext
  intro x
  change s (Γ x) = Γ (s x)
  have hs : s (s x) = x :=
    HigherReconstruction.Characteristic.Unfold.Smith.twice (chargeQ : E P → ℤ) x
  have h := actualSelectedOddAssembledCorrectedGauge_sign31 P R N Y a strict (s x)
  change s (Γ (s (s x))) = Γ (s x) at h
  rw [hs] at h
  exact h

theorem actualSelectedOddCorrectedGauge_read_fixed31 :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    Fixed (Characteristic.read (actualOddCorrectedGauge31 P G hG)) :=
  actualOddRead_fixed_of_periodCommute31 P _ (actualSelectedOddCorrectedGauge_periodCommute31 P R N Y a strict)

theorem actualSelectedOddCorrectedGauge_log_read_fixed31 :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    let D := actualOddCorrectedGauge31 P G hG - 1
    Fixed (Characteristic.read (logarithm D (actualOddCorrectedGaugeDeviationNilpotent31 P G hG))) := by
  let L := a.odd.toStrict
  let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
  let hG : GaugeData P G := (adjustment P R N Y a strict).1
  let Γ := actualOddCorrectedGauge31 P G hG
  let S := (actualOddPeriodFlip31 P).toLinearMap
  let D : Module.End k (W P) := Γ-1
  let nil : LocallyNilpotent D := actualOddCorrectedGaugeDeviationNilpotent31 P G hG
  let T := logarithm D nil
  change Fixed (Characteristic.read T)
  have hΓ : Commute S Γ := actualSelectedOddCorrectedGauge_periodCommute31 P R N Y a strict
  have hD : Commute S D := by
    change S * (Γ-1) = (Γ-1) * S
    rw [mul_sub,sub_mul,mul_one,one_mul,hΓ.eq]
  apply actualOddRead_fixed_of_periodCommute31 P T
  change S*T = T*S
  apply LinearMap.ext
  intro x
  change S (T x) = T (S x)
  let q := max (localBound D nil x) (localBound D nil (S x))
  have hx : T x = logAt D q x := logarithm_eq D nil x q (le_max_left _ _)
  have hsx : T (S x) = logAt D q (S x) := logarithm_eq D nil (S x) q (le_max_right _ _)
  rw [hx,hsx]
  simp only [logAt,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : W P => (binomial k i).derivative.eval 0 • z)
    (LinearMap.congr_fun (hD.pow_right i).eq x)

#print axioms actualSelectedOddCorrectedGauge_read_fixed31
#print axioms actualSelectedOddCorrectedGauge_log_read_fixed31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
end
