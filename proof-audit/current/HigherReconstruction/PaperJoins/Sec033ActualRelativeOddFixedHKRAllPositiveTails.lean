import HigherReconstruction.PaperJoins.Sec033ActualRelativeEvenHKRAllPositiveTails
import HigherReconstruction.PaperJoins.Sec033ActualRelativeOddEvenRoofGlueBack
import HigherReconstruction.PaperJoins.Sec033ActualOriginalSignedArityLiftPreservesRelativeBalance
import HigherReconstruction.PaperJoins.Sec031OriginalFirstTaylorOnEveryCompletePositiveStageIsQuasi

/-! Remark 3.3: the actual positive odd relative HKR lift and detection.
The original first Taylor coefficient, same literal restriction and
actual explicit total homotopy are used. No relative cohomology comparison
or extra strictness assumption is introduced. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open scoped Classical
variable {k I K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

def actualRelativeOddFirst33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) (p : ℤ) (x : LP k I) : Arrays P :=
  originalSignedArityLift31 P 1 (((Cubic.selected A o P).flow hw).first p x)

theorem actualRelativeOddFirst_properties33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {p r : ℤ} (hr : 1≤r) {x : LP k I}
    (hx : x ∈ Weight.space k I W p r) (he : Weight.EtaFree33 x) :
    let F := actualRelativeOddFirst33 A o P hw p x
    F ∈ tail P .fixed (W:ℤ) r p ∧ PeriodBalanced33 2 F ∧
      dAt P .fixed p F = 0 ∧ restrict P F = Cut.actualFirst P o W p x := by
  let T := (Cubic.selected A o P).flow hw
  have hpos := Weight.space_mono hr hx
  have heq : T.first p x = Cut.actualFirst P o W p x :=
    Stage.first_on_positive (Stage.Shift.selected_first A o P hw) p ⟨x,hpos⟩
  refine ⟨originalSignedArityLiftTakesEachEvenTailToFixedTail31 P 1 _ _ _ _ (T.first_weight hr hx),?_,?_,?_⟩
  · change PeriodBalanced33 2 (originalSignedArityLift31 P 1 (T.first p x))
    rw [heq]
    exact originalSignedArityLift_relative33 P (Cut.actualFirst_etaFree_balanced33 P o W hw p x hpos he) 1
  · exact genuine_odd_first_is_closed_on_every_completed_positive_input31 A o P hw p x hpos
  · change restrict P (originalSignedArityLift31 P 1 (T.first p x)) = _
    rw [originalSignedArityLiftRestrictsToInput31,heq]

/-- Relative quasi-surjectivity for the actual physical full odd target. -/
theorem actualRelativeOddFirst_lift33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {p r : ℤ} (hr : 1≤r) {y : Arrays P}
    (hy : y ∈ tail P .odd (W:ℤ) r p) (hb : PeriodBalanced33 2 y)
    (hc : dAt P .odd p y = 0) :
    ∃ x ∈ Weight.space k I W p r, Weight.EtaFree33 x ∧
      ∃ t ∈ tail P .odd (W:ℤ) r (p-1), PeriodBalanced33 2 t ∧
        actualRelativeOddFirst33 A o P hw p x + dAt P .odd (p-1) t = y := by
  have hres := (projection_every_tail P (W:ℤ) r).preserves hy
  have hresd : dAt P .even p (restrict P y) = 0 := by
    rw [(projection_every_tail P (W:ℤ) r).chain,hc,map_zero]
  obtain ⟨x,hx,he,t,ht,htb,heq⟩ :=
    Cut.actual_relative_HKR_even_lift33 P o W hw hr hres (periodBalanced_restrict33 P hb) hresd
  let F := actualRelativeOddFirst33 A o P hw p x
  have props : F ∈ tail P .fixed (W:ℤ) r p ∧ PeriodBalanced33 2 F ∧
      dAt P .fixed p F = 0 ∧ restrict P F = Cut.actualFirst P o W p x :=
    actualRelativeOddFirst_properties33 A o P hw hr hx he
  let f := y-F
  have hf : f ∈ tail P .odd (W:ℤ) r p :=
    (tail P .odd (W:ℤ) r p).sub_mem hy (tail_include P props.1)
  have hfb : PeriodBalanced33 2 f := (periodBalancedSpace33 (k:=k) (T:=P.S) 2).sub_mem hb props.2.1
  have hfclosed : dAt P .odd p f = 0 := by
    have fc : dAt P .odd p F = 0 := props.2.2.1
    change dAt P .odd p (y-F)=0
    rw [map_sub,hc,fc,sub_zero]
  have htEq : dAt P .even (p-1) t = restrict P f - 0 := by
    change dAt P .even (p-1) t = restrict P (y-F)-0
    rw [map_sub,props.2.2.2,sub_zero,←heq,add_sub_cancel_left]
  obtain ⟨_,_,u,hu,hub,hue⟩ := relative_even_slice_lift33 P hf hfb hfclosed ht htb
    ((tail P .even (W:ℤ) r p).zero_mem) (periodBalanced_zero33 (k:=k) (T:=P.S) 1) htEq
  refine ⟨x,hx,he,u,hu,hub,?_⟩
  rw [map_zero,sub_zero] at hue
  change F+dAt P .odd (p-1) u=y
  rw [hue]
  dsimp [f]
  abel

/-- Relative quasi-surjectivity for the SAME fixed-complex target, using
period-preserving Reynolds only on the actual primitive. -/
theorem actualRelativeFixedFirst_lift33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {p r : ℤ} (hr : 1≤r) {y : Arrays P}
    (hy : y ∈ tail P .fixed (W:ℤ) r p) (hb : PeriodBalanced33 2 y)
    (hc : dAt P .fixed p y = 0) :
    ∃ x ∈ Weight.space k I W p r, Weight.EtaFree33 x ∧
      ∃ t ∈ tail P .fixed (W:ℤ) r (p-1), PeriodBalanced33 2 t ∧
        actualRelativeOddFirst33 A o P hw p x + dAt P .fixed (p-1) t = y := by
  have hc' : dAt P .odd p y = 0 := hc
  obtain ⟨x,hx,he,u,hu,hub,hue⟩ := actualRelativeOddFirst_lift33 A o P hw hr
    (tail_include P hy) hb hc'
  let F := actualRelativeOddFirst33 A o P hw p x
  have hf := (actualRelativeOddFirst_properties33 A o P hw hr hx he).1
  have hf' : Fixed F := mem_fixed.mp hf.1.2
  have hy' : Fixed y := mem_fixed.mp hy.1.2
  refine ⟨x,hx,he,avg u,tail_avg P hu,periodBalanced_avg33 hub,?_⟩
  have h := congrArg avg hue
  change avg (F + δ (dg₁ P) (p-1) u) = avg y at h
  rw [map_add,avg_δ,avg_of_fixed hf',avg_of_fixed hy'] at h
  exact h

/-- Exact injectivity by literal restriction to the actual even HKR
map, on the original arbitrary relative source. -/
theorem actualRelativeOddFirst_detect33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {p r : ℤ} (hr : 1≤r) {x : LP k I}
    (hx : x ∈ Weight.space k I W p r) (he : Weight.EtaFree33 x) {t : Arrays P}
    (ht : t ∈ tail P .odd (W:ℤ) r (p-1))
    (eq : actualRelativeOddFirst33 A o P hw p x = dAt P .odd (p-1) t) : x=0 := by
  have props := actualRelativeOddFirst_properties33 A o P hw hr hx he
  have h := congrArg (restrict P) eq
  rw [props.2.2.2,←(projection_every_tail P (W:ℤ) r).chain] at h
  exact Cut.actual_relative_HKR_even_detect33 P o W hr hx
    ((projection_every_tail P (W:ℤ) r).preserves ht) h

#print axioms actualRelativeOddFirst_properties33
#print axioms actualRelativeOddFirst_lift33
#print axioms actualRelativeFixedFirst_lift33
#print axioms actualRelativeOddFirst_detect33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
