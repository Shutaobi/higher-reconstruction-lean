import HigherReconstruction.PaperJoins.Sec031OriginalPositiveCompletedOddTaylorFixedTailAndUnitForAllRates
import HigherReconstruction.PaperJoins.Sec031TrueSameEvenRestrictionForOriginalActualCubicODDMCUnderRecognizedDR
import HigherReconstruction.OddRoofFlowRows
import HigherReconstruction.OddRoofFlowRead

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open Finset
open scoped Classical
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]
variable {P : Palette k I} {W : ℕ}

/-- The true normalized diagonal coefficients of the new odd Taylor
operator, not a second gauge-equivalent map chosen a posteriori. -/
def originalFixedPointRow31 (T : Series P W) (x : LP k I) (n : ℕ) : Arrays P :=
  originalSignedArityLift31 P (n+1) (T.pointRow x n)

theorem originalFixedPointRowIsTheGenuineDividedRepeat31 (T : Series P W) (x : LP k I) (n : ℕ) :
    originalFixedPointRow31 T x n =
      ((Nat.factorial (n+1):k)⁻¹) • originalCompletedOddTaylor31 T (List.replicate (n+1) (0,x)) := by
  rw [originalFixedPointRow31,←Stage.Shift.summand_at T x n,Stage.Shift.summand,
    map_smul,originalCompletedOddTaylor31,List.length_replicate]

private theorem originalFixedPointRowIsAdic31 (T : Series P W) (x : LP k I)
    (hx : x ∈ Weight.Pos k I W 1) :
    Adic P .fixed (W:ℤ) 1 (originalFixedPointRow31 T x) := by
  have H (n : ℕ) : originalFixedPointRow31 T x n ∈ tail P .fixed (W:ℤ) ((n:ℤ)+1) 1 :=
    originalSignedArityLiftTakesEachEvenTailToFixedTail31 P _ _ _ _ _ (T.point_grows hx n)
  exact ⟨fun n => tail_mono P (show 1≤(n:ℤ)+1 by omega) (H n),
     fun m=>⟨m,fun n hn=>tail_mono P (show (m:ℤ)+1≤n+1 by omega) (H n)⟩⟩

def originalPositiveFixedTaylorSum31 (T : Series P W) (x : LP k I) (hx : x∈Weight.Pos k I W 1) :
    Arrays P :=
  atOne P (j:=.fixed) (M:=W) (p:=1) ⟨originalFixedPointRow31 T x,originalFixedPointRowIsAdic31 T x hx⟩

/-- The sum converges in the original fixed filtered topology, with the
first m true normalized Taylor rows giving the residue at weight m+1. -/
theorem originalPositiveFixedTaylorCompleteCut31 (T : Series P W) (x : LP k I)
    (hx : x∈Weight.Pos k I W 1) :
    originalPositiveFixedTaylorSum31 T x hx ∈ Pos P .fixed (W:ℤ) 1 ∧
    ∀ m : ℕ, originalPositiveFixedTaylorSum31 T x hx - ∑ r∈range m,originalFixedPointRow31 T x r
      ∈ tail P .fixed (W:ℤ) ((m:ℤ)+1) 1 := by
  let q := originalFixedPointRow31 T x
  let a := originalFixedPointRowIsAdic31 T x hx
  have H := atOne_spec P (j:=.fixed) (M:=W) (p:=1) ⟨q,a⟩
  refine ⟨H.1,?_⟩
  intro m
  obtain ⟨N,hN⟩ := H.2 m
  have e := hN _ (le_max_left N m)
  have d := partial_diff P (a:=q) (j:=.fixed) (M:=W) (p:=1) (s:=(m:ℤ)+1)
    (fun i hi => tail_mono P (show (m : ℤ) + 1 ≤ (i : ℤ) + 1 by omega)
      (originalSignedArityLiftTakesEachEvenTailToFixedTail31 P (i+1) (W:ℤ) ((i:ℤ)+1) 1
        (T.pointRow x i) (T.point_grows hx i))) (le_max_right N m)
  simpa only [sub_add_sub_cancel] using (tail P .fixed (W:ℤ) ((m:ℤ)+1) 1).add_mem e d

/-- The literal PBW restriction carries the completed sum to the original
selected even Taylor sum. This is exact equality of complete arrays, not
an identity on the associated graded or an agreement up to homotopy. -/
theorem originalPositiveFixedTaylorSumHasExactlyTheOriginalEvenSum31
    (T : Series P W) (x : LP k I) (hx : x∈Weight.Pos k I W 1) :
    restrict P (originalPositiveFixedTaylorSum31 T x hx) = T.star x := by
  apply (T.point_grows hx).unique
  intro m
  have h := tail_literal P ((originalPositiveFixedTaylorCompleteCut31 T x hx).2 m)
  simpa only [map_sub,map_sum,originalFixedPointRow31,originalSignedArityLiftRestrictsToInput31] using h

/-- The same actual cubic f is in the fibre of its original even graph
vertex, with the precise odd Taylor sum and no MC hypothesis in this
equality. Establishing curvature=0 for this sum is a distinct assertion. -/
theorem actual_normalized_odd_sum_has_same_even_graph_vertex31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {W : ℕ}
    (hW : 3<W) {f:MvPowerSeries I k} (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    let h : 1<W := by omega
    let T := (Cubic.selected A o P).flow h
    let x := Weight.source f
    let hx := ((Weight.actual k o W).vertices x).mp (Weight.source_point o hW hf)
    restrict P (originalPositiveFixedTaylorSum31 T x hx.1) =
      evenPoint P (((Cubic.selected A o P).geometry.family P).actual f) := by
  dsimp only
  let h : 1<W := by omega
  let T := (Cubic.selected A o P).flow h
  have hx := ((Weight.actual k o W).vertices (Weight.source f)).mp (Weight.source_point o hW hf)
  exact (originalPositiveFixedTaylorSumHasExactlyTheOriginalEvenSum31 T (Weight.source f) hx.1).trans
    ((Stage.Shift.evaluation_iff T hx.1 _).mp (Stage.Shift.selected_evaluation A o P h hW hf)).symm

#print axioms originalFixedPointRowIsTheGenuineDividedRepeat31
#print axioms originalPositiveFixedTaylorCompleteCut31
#print axioms originalPositiveFixedTaylorSumHasExactlyTheOriginalEvenSum31
#print axioms actual_normalized_odd_sum_has_same_even_graph_vertex31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
