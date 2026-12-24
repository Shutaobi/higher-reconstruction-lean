import HigherReconstruction.PaperJoins.Sec033ActualRelativeLocalBarLogarithm
import HigherReconstruction.PaperJoins.Sec033ActualRelativeBraceBracketHHDifferential
import HigherReconstruction.OddRoofOrbitValue

/-! Remark3.3: the genuine positive path constructed by the original
gauge proof is relative, assuming the actual whole Taylor comparison
was period-balanced. The original log and iterated brackets are used. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open Finset
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)
set_option maxHeartbeats 1000000
set_option maxRecDepth 2500

/-- Relative balance survives the original adic reach relation because
both compared words have the same length and therefore the same exact
old cutoff. -/
theorem periodBalanced_reaches33 {j : Side} {M p : ℤ} {s : ℤ} {a : ℕ→Arrays P} {f : Arrays P}
    (ha : ∀ i,PeriodBalanced33 s (a i)) (hf : Reaches P j M p a f) :
    PeriodBalanced33 s f := by
  intro l r b i n x m
  let w := l++(b,i)::r
  let v := l++(b,i+s*n)::r
  let t := cutoff I M p w.length
  have hl : v.length=w.length := by simp [v,w]
  obtain ⟨N,hN⟩:=hf t
  let g := ∑ i∈range N,a i
  have htail : f-g∈tail P j M ((t:ℤ)+1) p := hN N le_rfl
  have hw : f w=g w := sub_eq_zero.mp (word_vanish P htail w le_rfl)
  have hv : f v=g v := sub_eq_zero.mp (word_vanish P htail v (by rw [hl]))
  have hgb : PeriodBalanced33 s g :=
    (periodBalancedSpace33 (k:=k) (T:=P.S) s).sum_mem fun i _=>ha i
  change f v (x,m+s*n)=f w (x,m)
  rw [hw,hv]
  exact hgb l r b i n x m

theorem actualGaugeLog_relative33 {f : Arrays P} (hf : GaugeData P f)
    (hb : PeriodBalanced33 2 f) :
    PeriodBalanced33 2 (gaugeLog P f hf) :=
  Gauge.relativeActualLogarithm33 hb (nilpotence P hf)

omit [CharZero k] in
private theorem actualRelativeY33 {X U : Arrays P}
    (hx : PeriodBalanced33 2 X) (hu : PeriodBalanced33 2 U) (n : ℕ) :
    PeriodBalanced33 2 (Gauge.Y (gr P) X U n) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Gauge.Y]
    exact periodBalanced_smul33 (periodBalanced_bracket33 true P.g 2 0 1
      (by decide) hx ih) _

/-- Both time-coefficients of the original odd gauge interval have the
correct relative period balancing, including the actual positive
correction after subtracting multiplication. -/
theorem actualGaugeCoefficients_relative33 {X U : Arrays P}
    (hx : PeriodBalanced33 2 X) (hu : PeriodBalanced33 2 (U-(d P).m)) :
    (∀ n,PeriodBalanced33 2 (Gauge.correction (d P) X U n)) ∧
      (∀ n,PeriodBalanced33 2 (Gauge.dt X n)) := by
  have hm : PeriodBalanced33 2 (d P).m := by
    rw [d,dg₁_m]
    exact periodBalanced_muOdd33 P
  have hb : PeriodBalanced33 2 U := by
    have e := periodBalanced_add33 hu hm
    rwa [sub_add_cancel] at e
  constructor
  · rintro (_|n)
    · exact hu
    · exact actualRelativeY33 P hx hb (n+1)
  · rintro (_|n)
    · exact (periodBalancedSpace33 (k:=k) (T:=P.S) 2).neg_mem hx
    · exact periodBalanced_zero33 2

/-- The same actual native interval, not an arbitrary path chosen from
the absolute component class. -/
theorem actualRelativeGaugeInterval33 {M : ℤ} {f U V : Arrays P}
    (hf : GaugeData P f) (hb : PeriodBalanced33 2 f)
    (large : 3*((Fintype.card I:ℤ)+1)<M)
    (pos : U-(d P).m∈Pos P .odd M 1) (hpos : PeriodBalanced33 2 (U-(d P).m))
    (gu : HigherReconstruction.Characteristic.ArrayGraded (gr P) 1 U) (hu : U []=0) (hv : V []=0)
    (h : Intertwines P f U V)
    (sq : (insertionBar (gr P) U).comp (insertionBar (gr P) U)=0) :
    let a := Gauge.correction (d P) (gaugeLog P f hf) U
    let b := Gauge.dt (gaugeLog P f hf)
    MCInterval P .odd M (U-(d P).m) (V-(d P).m) a b ∧
      (∀ n,PeriodBalanced33 2 (a n)) ∧ (∀ n,PeriodBalanced33 2 (b n)) ∧
      PeriodBalanced33 2 (V-(d P).m) := by
  have e := gauge_interval P hf large pos gu hu hv h sq
  have hb' := actualGaugeCoefficients_relative33 P (actualGaugeLog_relative33 P hf hb) hpos
  exact ⟨e,hb'.1,hb'.2,periodBalanced_reaches33 P hb'.1 e.finish⟩

#print axioms periodBalanced_reaches33
#print axioms actualGaugeLog_relative33
#print axioms actualGaugeCoefficients_relative33
#print axioms actualRelativeGaugeInterval33
end HigherReconstruction.OddRoof.Taylor.Prism
