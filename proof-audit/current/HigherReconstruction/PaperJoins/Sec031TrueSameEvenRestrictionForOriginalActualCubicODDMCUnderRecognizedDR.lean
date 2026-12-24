import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.HHAngularCFDictionary
import HigherReconstruction.PaperJoins.Sec031OriginalDREquivalenceOnActualPiZeroWithoutGlobalInverse
/-! The filtered graph on the original even and odd endpoints is the same graph.
A second actual fixed Maurer--Cartan lift with that very even restriction
need not agree as arrays; the original DR component map forces the same component.
No arbitrary simplicial inverse, separate vertex axiom, or computed odd CF(7)
on mixed words is invoked. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open DR.Simplicial
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 1000000

/-- In the actual fixed mapping fibre of one even vertex, DR gives
a path, not equality of the two arbitrary fixed cochains. -/
theorem actual_same_restriction_fixed_vertices_are_joined31
    (P : Palette k I) (M : ℤ) (dr : ActualDRPiZero31 k I) {x y : Arrays P}
    (hx : MC P .fixed M x) (hy : MC P .fixed M y)
    (e : restrict P x = restrict P y) :
    Joined P .fixed M x y ∧ Joined P .odd M x y := by
  have hleft := map_MC P (literal_DR P M) hx
  have hright := map_MC P (literal_DR P M) hy
  have shared : Joined P .even M (restrict P x) (restrict P y) := by
    rw [← e] at hright ⊢
    exact ⟨hleft,hright,.refl _⟩
  have fixed := (consumeActualDRPiZero31 dr).1 P .fixed .even M (restrict P)
    (literal_DR P M) x y hx hy shared
  exact ⟨fixed,map_joined P (inclusion_DR P M) fixed⟩

/-- The particular original graph evaluating f yields the original fixed odd
MC point, not just an existential MC vertex over an unspecified scalar. -/
theorem actual_original_cubic_both_MC_and_its_even_value31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {W : ℕ}
    (cf : Unsuspend.PropositionA5 A o P)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f : MvPowerSeries I k} (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    let N := ((Cubic.selected A o P).geometry.family P).actual f
    MC P .fixed (W:ℤ) (oddPoint P N) ∧ MC P .odd (W:ℤ) (oddPoint P N) ∧
      restrict P (oddPoint P N)=evenPoint P N := by
  let N := ((Cubic.selected A o P).geometry.family P).actual f
  change MC P .fixed (W:ℤ) (oddPoint P N) ∧ MC P .odd (W:ℤ) (oddPoint P N) ∧ _
  have sq : ParitySquare P N := selected_square
    ((Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf))
    large hf
  have v := diagram P N large sq
  exact ⟨v.1,v.2.1,endpoint_restrict P N⟩

/-- A genuinely computed completed fixed lift, if substituted for x, has the
same *original odd component* as the paper's fixed endpoint of the same f. -/
theorem actual_any_fixed_lift_with_original_even_value_is_in_original_odd_component31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {W : ℕ}
    (cf : Unsuspend.PropositionA5 A o P) (dr : ActualDRPiZero31 k I)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f : MvPowerSeries I k} (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    {x : Arrays P} (hx : MC P .fixed (W:ℤ) x)
    (value : restrict P x=evenPoint P (((Cubic.selected A o P).geometry.family P).actual f)) :
    Joined P .odd (W:ℤ) x (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f)) := by
  have h := actual_original_cubic_both_MC_and_its_even_value31 A o P cf large hf
  exact (actual_same_restriction_fixed_vertices_are_joined31 P _ dr hx h.1 (value.trans h.2.2.symm)).2

/-- Component equality of the two original graph endpoints is *equivalent* to
the original source connection; both maps are applications of the recognized
external DR statement, on the same marked original vertices. -/
theorem same_two_original_odd_vertices_iff_source_via_one_recognized_DR31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) {W : ℕ}
    (cf : Unsuspend.PropositionA5 A o P) (dr : ActualDRPiZero31 k I)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f g : MvPowerSeries I k} (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Joined P .odd (W:ℤ) (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual g)) ↔
       Weight.Connected o W (Weight.source f) (Weight.source g) := by
  have d := consumeActualDRPiZero31 dr
  exact selected_components
    ((Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf))
    (d.2 P o W) d.1 large hf hg

#print axioms actual_same_restriction_fixed_vertices_are_joined31
#print axioms actual_original_cubic_both_MC_and_its_even_value31
#print axioms actual_any_fixed_lift_with_original_even_value_is_in_original_odd_component31
#print axioms same_two_original_odd_vertices_iff_source_via_one_recognized_DR31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
