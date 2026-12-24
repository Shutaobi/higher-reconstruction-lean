import HigherReconstruction.PaperJoins.Sec033ActualRelativeFullTaylorComposition
import HigherReconstruction.ContactBarLogAssemble

/-! Remark3.3 the actual locally finite bar logarithm of the SAME
period-linear coalgebra automorphism remains relative in every Taylor
slot. This is stronger than preservation of the unary period class. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Gauge
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.BarLog
open scoped Classical
variable {k T : Type*} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500

private theorem read_id_relative33 (s : ℤ) :
    PeriodBalanced33 s (Characteristic.read (1 : Module.End k (Words k (T×ℤ)))) := by
  apply periodBalanced_of_tagged33
  intro w
  cases w with
  | nil =>
    simp [Characteristic.read,corestrict_word,periodTagTotal33]
  | cons a w =>
    cases w with
    | nil =>
      simp only [List.map_cons,List.map_nil,Characteristic.read,Module.End.one_apply,
        corestrict_word,periodTagTotal33,List.sum_cons,List.sum_nil,add_zero,shift_single]
      rfl
    | cons b w =>
      simp [Characteristic.read,corestrict_word]

private theorem power_deviation_vacuum33 (c : Co k (T×ℤ)) (n : ℕ) :
    corestrict ((deviation c ^ n) 1) = 0 := by
  cases n with
  | zero => rw [pow_zero,Module.End.one_apply,←word_nil,corestrict_word]
  | succ n =>
    have h : deviation c (1 : Words k (T×ℤ)) = 0 := by
      rw [←word_nil]
      exact step_empty c
    rw [pow_succ,Module.End.mul_apply,h,map_zero,map_zero]

private theorem read_power_is_taylor33 (c : Co k (T×ℤ)) (n : ℕ) :
    corestrict.comp (deviation c ^ n) = taylor (Characteristic.read (deviation c ^ n)) := by
  apply ext_word
  intro w
  cases w with
  | nil =>
    rw [LinearMap.comp_apply,taylor_word,word_nil]
    exact power_deviation_vacuum33 c n
  | cons a w =>
    rw [LinearMap.comp_apply,taylor_word]
    rfl

/-- Each actual power of the deviation from identity has a relative
Taylor read. No uniform nilpotence is needed for this algebraic step. -/
theorem relativeReadDeviationPower33 {s : ℤ} {c : Co k (T×ℤ)}
    (hc : PeriodBalanced33 s c) (n : ℕ) :
    PeriodBalanced33 s (Characteristic.read (deviation c ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact read_id_relative33 s
  | succ n ih =>
    have H : Characteristic.read (deviation c ^ (n+1)) =
        (fun w => taylor (Characteristic.read (deviation c ^ n)) (expand c (word w))) -
          Characteristic.read (deviation c ^ n) := by
      funext w
      rw [Characteristic.read,pow_succ,Module.End.mul_apply,deviation,LinearMap.sub_apply,
        Module.End.one_apply,map_sub,map_sub]
      change (corestrict.comp (deviation c ^ n)) (expand c (word w)) -
        Characteristic.read (deviation c ^ n) w = _
      rw [read_power_is_taylor33]
      rfl
    rw [H]
    exact (periodBalancedSpace33 (k:=k) (T:=T) s).sub_mem (relativeTaylorComposition33 ih hc) ih

variable [CharZero k]

/-- The assembled old logarithm is relative. For any two translated
words, choose one common actual finite local bound; every summand is
the SAME relative deviation power. -/
theorem relativeActualLogarithm33 {s : ℤ} {c : Co k (T×ℤ)}
    (hc : PeriodBalanced33 s c) (nil : LocallyNilpotent (deviation c)) :
    PeriodBalanced33 s (Characteristic.read (logarithm (deviation c) nil)) := by
  apply periodBalanced_of_tagged33
  intro w
  let x := word (k:=k) (w.map (periodApplyTag33 s))
  let y := word (k:=k) (w.map Prod.fst)
  let q := max (localBound (deviation c) nil x) (localBound (deviation c) nil y)
  change corestrict (logarithm (deviation c) nil x) =
    shift (s*periodTagTotal33 w) (corestrict (logarithm (deviation c) nil y))
  rw [logarithm_eq (deviation c) nil x q (le_max_left _ _),
    logarithm_eq (deviation c) nil y q (le_max_right _ _),log_explicit]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (((-1:k)^i / ((i+1:ℕ):k)) • ·)
  exact periodBalanced_tagged33 (relativeReadDeviationPower33 hc (i+1)) w

#print axioms relativeReadDeviationPower33
#print axioms relativeActualLogarithm33
end HigherReconstruction.OddRoof.Taylor.Gauge
