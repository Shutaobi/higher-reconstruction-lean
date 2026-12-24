import HigherReconstruction.PaperJoins.Sec033ActualRelativeOriginalCubicSourceFromBalancedOddInterval
import HigherReconstruction.PaperJoins.Sec033ActualFixedPeriodNormalizationNoScalarAndCrossVariableRight
import HigherReconstruction.PaperJoins.Sec033ActualRelativeNormalizedAdjustedArrayAllShifts
import HigherReconstruction.PaperJoins.Sec033ActualEvenGaugeLogWitnessAndGraphBalance
import HigherReconstruction.OddRoofAdjusted
import HigherReconstruction.HHAngularEdgeCompiler
import HigherReconstruction.HHAngularRoofGeometry

/-! The actual original strict Taylor route, not just its cohomology
period mark, gives the relative gauge of the selected angular geometry.
Even and odd are kept separate because arbitrary odd paths cannot be
restricted strictly to the even algebra. The odd target is the genuine
transported full graph, and only its fixed restriction is identified with
the normalized even angular graph. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open NativeOddPhysicalRows31
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Grid.Sym.Power.Slice.Indexed LinearRoof
open scoped Classical
variable {k I J K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {W : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (R : Palette k J)
variable (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P)
variable (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
variable {f : MvPowerSeries I k} {g : MvPowerSeries J k}
variable (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
variable (hg : g∈IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
set_option maxHeartbeats 1850000
set_option maxRecDepth 4000


include hw cf large hf hg in
theorem actualOriginalEvenRelativeGaugeRight33
    (dr : ActualRelativeNativeDRPiZeroInput33 k I K)
    {F : List (E P)→Letters k (E R)}
    (a : Unary.Taylor.Input P.evenFrame R.evenFrame F (operations P (((Cubic.selected A o P).geometry.family P).actual f) false) (operations R (((Cubic.selected A o P).geometry.family R).actual g) false))
    (strict : HHBarMap.Strict (P.u,0) (R.u,0) F)
    (bal : RelativePeriodArray33 1 F) :
    ∃ e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries I k,e g=f := by
  have seven : Grid.Sym.Power.Slice.Indexed.Seven (Stokes.augment (Configuration.raw A o P)) o :=
    (Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf)
  have sq := selected_square seven large hf
  let L := a.even.toStrict
  obtain ⟨X,log,_,path⟩ := even_gauge P R (((Cubic.selected A o P).geometry.family P).actual f) (((Cubic.selected A o P).geometry.family R).actual g) a strict large sq
  have hAdj : PeriodBalanced33 1 (Unary.Taylor.adjusted P.evenFrame R.evenFrame F L) :=
    periodBalanced_of_slot33 (P.relativeEvenAdjusted33 R a bal strict)
  have hLog := actualAnyRelativeLogWitness33 P log hAdj
  have hN : PeriodBalanced33 1 (operations P (((Cubic.selected A o P).geometry.family P).actual f) false-(dg₀ P).m) := by
    rw [dg₀_m]
    exact periodBalanced_evenGraph33 P (((Cubic.selected A o P).geometry.family P).actual f)
  have hC := actualEvenGaugeCoefficients_relative33 P hLog hN
  rw [(Cubic.selected A o P).geometry.endpoint] at path
  have e := actualRelativeSourceFromBalancedEvenInterval33 dr A o P hw cf large hf
    (normalized_order L hg) path hC.1 hC.2
  exact actualFixedPeriodRelativeSourceRight33 L (P.relativeEvenInput_fixedPeriod33 R a bal strict) o hw e

include hw cf large hf hg in
theorem actualOriginalOddRelativeGaugeRight33
    (dr : ActualRelativeNativeDRPiZeroInput33 k I K)
    {F : List (E P)→Letters k (E R)}
    (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P (((Cubic.selected A o P).geometry.family P).actual f) true) (operations R (((Cubic.selected A o P).geometry.family R).actual g) true))
    (strict : HHBarMap.Strict (P.u,0) (R.u,0) F)
    (bal : RelativePeriodArray33 2 F) :
    ∃ e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries I k,e g=f := by
  have seven : Grid.Sym.Power.Slice.Indexed.Seven (Stokes.augment (Configuration.raw A o P)) o :=
    (Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf)
  have sq := selected_square seven large hf
  let L := a.odd.toStrict
  let V := upOps L P R (((Cubic.selected A o P).geometry.family R).actual g)
  obtain ⟨gauge,cmp⟩ := adjustment P R (((Cubic.selected A o P).geometry.family P).actual f) (((Cubic.selected A o P).geometry.family R).actual g) a strict
  have hAdj : PeriodBalanced33 2 (Unary.Taylor.adjusted P.oddFrame R.oddFrame F L) :=
    periodBalanced_of_slot33 (P.relativeOddAdjusted33 R a bal strict)
  have s₁ := (((Cubic.selected A o P).geometry.family P).actual f).grade.square true sq
  have s₂ := target_square P gauge cmp s₁
  have m₁ := (odd_MC_iff P (((Cubic.selected A o P).geometry.family P).actual f) large).mpr s₁
  have pos : operations P (((Cubic.selected A o P).geometry.family P).actual f) true-(d P).m∈Pos P .odd (W:ℤ) 1 := by
    rw [d,dg₁_m]
    exact tail_include P m₁.1
  have hN : PeriodBalanced33 2 (operations P (((Cubic.selected A o P).geometry.family P).actual f) true-(d P).m) := by
    rw [d,dg₁_m]
    exact periodBalanced_oddGraph33 P (((Cubic.selected A o P).geometry.family P).actual f)
  have hv : V []=0 := transfer_uncurved L P R (((Cubic.selected A o P).geometry.family R).actual g)
  obtain ⟨path,ha,hb,_⟩ := actualRelativeGaugeInterval33 P gauge hAdj large pos hN
    (graph_graded P (((Cubic.selected A o P).geometry.family P).actual f) true) (uncurved_graph P (((Cubic.selected A o P).geometry.family P).actual f) true) hv cmp s₁
  obtain ⟨v,hv₀,eq⟩ := reaches_exists P path.alpha
  rw [reaches_unique P eq path.finish] at hv₀
  have m₂ := target_fixed P hv₀ hv (transfer_fixed L P R (((Cubic.selected A o P).geometry.family R).actual g)) s₂
  have vRead : HigherReconstruction.OddRoof.Taylor.restrict P (V-(d P).m) =
      evenPoint P (((Cubic.selected A o P).geometry.family P).actual (normalized (downstairs L) g)) := by
    rw [d,dg₁_m]
    change HigherReconstruction.OddRoof.Taylor.restrict P (upOps L P R (((Cubic.selected A o P).geometry.family R).actual g)-mu₁ P) = _
    rw [←transfer_odd_point L P R (((Cubic.selected A o P).geometry.family R).actual g),transfer_points L P R (((Cubic.selected A o P).geometry.family R).actual g)]
    exact (Cubic.selected A o P).geometry.endpoint (downstairs L) g
  have startEq : operations P (((Cubic.selected A o P).geometry.family P).actual f) true-(d P).m=oddPoint P (((Cubic.selected A o P).geometry.family P).actual f) := by
    rw [d,dg₁_m]
    rfl
  rw [startEq] at path
  have e := actualRelativeSourceFromBalancedOddInterval33 dr A o P hw cf large hf
    (normalized_order (downstairs L) hg) m₂ vRead path ha hb
  exact actualFixedPeriodRelativeSourceRight33 (downstairs L)
    (actualFixedOddPeriodDownstairs33 L (P.relativeOddInput_fixedPeriod33 R a bal strict)) o hw e

include hw cf large hf hg in
theorem actualOriginalSelectedStrictRelativeRouteRight33
    (dr : ActualRelativeNativeDRPiZeroInput33 k I K) (d₀ : Bool)
    (q : (((Cubic.selected A o P).geometry.family P).source f hf).UnitalComparison (((Cubic.selected A o P).geometry.family R).source g hg) d₀)
    (bal : RelativePeriodArray33 (Characteristic.Unfold.factor d₀) q.arrow.terms) :
    ∃ e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries I k,e g=f := by
  cases d₀
  · exact actualOriginalEvenRelativeGaugeRight33 A o P R hw cf large hf hg dr
      ((((Cubic.selected A o P).geometry.family P).source f hf).even_input (((Cubic.selected A o P).geometry.family R).source g hg) q.arrow) q.strict bal
  · exact actualOriginalOddRelativeGaugeRight33 A o P R hw cf large hf hg dr
      ((((Cubic.selected A o P).geometry.family P).source f hf).odd_input (((Cubic.selected A o P).geometry.family R).source g hg) q.arrow) q.strict bal

#print axioms actualOriginalEvenRelativeGaugeRight33
#print axioms actualOriginalOddRelativeGaugeRight33
#print axioms actualOriginalSelectedStrictRelativeRouteRight33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
