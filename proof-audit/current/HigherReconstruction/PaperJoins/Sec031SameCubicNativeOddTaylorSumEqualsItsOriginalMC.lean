import HigherReconstruction.PaperJoins.Sec031ConjugatedOddTaylorLiftOnEveryInputEqualsOriginalAngularOperation
import HigherReconstruction.PaperJoins.Sec031ActualCompletedOddWeightedTaylorSumRecoversSameOriginalEvenVertex
import HigherReconstruction.PaperJoins.Sec031TrueSameEvenRestrictionForOriginalActualCubicODDMCUnderRecognizedDR
import HigherReconstruction.OddRoofFlowGraph
import HigherReconstruction.OddRoofSymContact

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow Graph Finset
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 900000

def originalOddAngularRowOfSameNetwork31 (P:Palette k I) (N:Network P) (n:ℕ) : Arrays P :=
  lift true P.g P.g 1 (fun w=>correction (select P n (N.terms w.length)) w)

/-- Same signed, labelled angular graph subset, not just the same Fourier support. -/
theorem genuineOddAngularIsTrueInterpolantOfSameAerialSlice31
    (P:Palette k I) (N:Network P) (n:ℕ) :
    originalSignedArityLift31 P (n+1) (angularRow P N n) = originalOddAngularRowOfSameNetwork31 P N n := by
  apply genuineSignedArityLiftIsOddAngularOnAllWords31
  intro w a ha
  exact (Graph.properties ha).2.1

theorem oddGraphSumOverRealAerialNumber31 (P:Palette k I) (N:Network P)
    (w : List (E P)) {m : ℕ} (e:w.length≤m+2) :
    oddPoint P N w = ∑n∈range m, originalOddAngularRowOfSameNetwork31 P N n w := by
  by_cases h:w.length<3
  · rw [odd_low P N h]
    symm
    apply sum_eq_zero
    intro n _
    rw [originalOddAngularRowOfSameNetwork31,lift,vanish _ (show (w.map Prod.fst).length<3 by rwa [List.length_map]),
      map_zero,smul_zero]
  · have hz : mu₁ P w=0 := by
      match w with
      | [] | [_] | [_,_] => simp at h
      | _::_::_::_ => rfl
    have he:3≤(w.map Prod.fst).length:=by rw [List.length_map];omega
    rw [oddPoint,Pi.sub_apply,hz,sub_zero,operations,lift,N.higher he,
      counted_sum P _ _ (m:=m) (by rwa [List.length_map]),map_sum,smul_sum]
    rfl

private theorem oddFixedGraphRepeatIsTheOriginalRow31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I) {W:ℕ}
    (h:1<W) (hW:3<W) {f:MvPowerSeries I k} (hf:f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) (n:ℕ) :
    originalFixedPointRow31 ((Cubic.selected A o P).flow h) (Weight.source f) n=
      originalOddAngularRowOfSameNetwork31 P (((Cubic.selected A o P).geometry.family P).actual f) n := by
  let C := Cubic.selected A o P
  have he : (C.flow h).pointRow (Weight.source f) n=angularRow P ((C.geometry.family P).actual f) n :=
    Grid.Sym.angular h (C.program.certified C.labels W) (C.program.first C.labels W) hf
      (C.program.pure C.labels W) hW n
  exact (congrArg (fun v:Arrays P=>originalSignedArityLift31 P (n+1) v) he).trans
    (genuineOddAngularIsTrueInterpolantOfSameAerialSlice31 P _ n)

/-- Literal equality of the computed complete odd Taylor push-forward and the paper's
odd MC vertex for the same f, not just an equality of ρ-images, selected π₀ classes, or
formal gauge types. Its proof is row-by-row on the *actual* non-polynomial f. -/
theorem same_original_cubic_odd_Taylor_sum_is_the_actual_odd_vertex31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I) {W:ℕ}
    (h:1<W) (hW:3<W) {f:MvPowerSeries I k} (hf:f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    let x:=Weight.source f
    let hpos:=((Weight.actual k o W).vertices x).mp (Weight.source_point o hW hf)
    originalPositiveFixedTaylorSum31 ((Cubic.selected A o P).flow h) x hpos.1=
      oddPoint P (((Cubic.selected A o P).geometry.family P).actual f) := by
  let T := (Cubic.selected A o P).flow h
  let N := ((Cubic.selected A o P).geometry.family P).actual f
  let x := Weight.source f
  have hp : x∈Weight.Pos k I W 1 := (((Weight.actual k o W).vertices x).mp (Weight.source_point o hW hf)).1
  change originalPositiveFixedTaylorSum31 T x hp=oddPoint P N
  funext w
  let m := max (cutoff I (W:ℤ) 1 w.length) w.length
  have hc := word_vanish P ((originalPositiveFixedTaylorCompleteCut31 T x hp).2 m) w
     (show cutoff I (W:ℤ) 1 w.length≤m by exact le_max_left _ _)
  have hw : originalPositiveFixedTaylorSum31 T x hp w=∑r∈range m,originalFixedPointRow31 T x r w := by
    simpa only [Pi.sub_apply,sub_eq_zero,Finset.sum_apply] using hc
  calc
    _ = _ := hw
    _ = ∑r∈range m,originalOddAngularRowOfSameNetwork31 P N r w := by
      apply Finset.sum_congr rfl
      intro r _
      exact congrFun (oddFixedGraphRepeatIsTheOriginalRow31 A o P h hW hf r) w
    _ = oddPoint P N w := by
      have hm : w.length ≤ m := le_max_right _ _
      exact (oddGraphSumOverRealAerialNumber31 P N w (show w.length ≤ m+2 by omega)).symm

/-- No curvature/MC hypothesis on the computed odd Taylor value. Evaluation
on a general source word is not inferred from this diagonal specialization. -/
theorem physical_odd_Taylor_series_has_zero_MC_curvature_on_every_original_cubic31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I) {W:ℕ}
    (cf:Unsuspend.PropositionA5 A o P) (large:3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f:MvPowerSeries I k} (hf:f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    let h:1<W:=by omega
    let hW:3<W:=by omega
    let hp:=(((Weight.actual k o W).vertices (Weight.source f)).mp (Weight.source_point o hW hf)).1
    let value:=originalPositiveFixedTaylorSum31 ((Cubic.selected A o P).flow h) (Weight.source f) hp
    MC P .fixed (W:ℤ) value ∧ MC P .odd (W:ℤ) value := by
  have h :1<W:=by omega
  have hW:3<W:=by omega
  let x:=Weight.source f
  have hp : x∈Weight.Pos k I W 1 := (((Weight.actual k o W).vertices x).mp (Weight.source_point o hW hf)).1
  let y:=originalPositiveFixedTaylorSum31 ((Cubic.selected A o P).flow h) x hp
  change MC P .fixed (W:ℤ) y ∧ MC P .odd (W:ℤ) y
  have e : y=oddPoint P (((Cubic.selected A o P).geometry.family P).actual f) :=
    same_original_cubic_odd_Taylor_sum_is_the_actual_odd_vertex31 A o P h hW hf
  rw [e]
  have q := Stage.Shift.actual_original_cubic_both_MC_and_its_even_value31 A o P cf large hf
  exact ⟨q.1,q.2.1⟩

#print axioms genuineOddAngularIsTrueInterpolantOfSameAerialSlice31
#print axioms same_original_cubic_odd_Taylor_sum_is_the_actual_odd_vertex31
#print axioms physical_odd_Taylor_series_has_zero_MC_curvature_on_every_original_cubic31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
