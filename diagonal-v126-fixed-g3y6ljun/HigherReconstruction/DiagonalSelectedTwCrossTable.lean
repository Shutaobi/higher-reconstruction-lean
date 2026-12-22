import HigherReconstruction.DiagonalSelectedTwCrossInterval
import HigherReconstruction.HHAngularCFPointed
import HigherReconstruction.PeifferPureCFProgram

/-! # The measured angular interval at the selected table

Here even rank equality is recovered from the unary part of the
given (unmarked) arrow. There is only one A5, at the left table.
The right table uses the same list of ground templates, with the
A4 identity transported by rank. Use the unary map of the actual
comparison, not this auxiliary reindexing, to normalize the endpoint.
-/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
  {k I J : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Star.Analytic K k} {o : Weight.Labels I}
  {T : Palette k I} (R : Palette k J) {W : ℕ}
  {f : MvPowerSeries I k} {g : MvPowerSeries J k} {d : Bool}
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 225000
set_option maxRecDepth 8100

theorem palette_of_A5
    (a : A5 A o T) (cos : Graph.COS41.{0,0} k)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (q : ((Cubic.selected A o T).geometry.family T).Cross ((Cubic.selected A o T).geometry.family R) f g d) :
    ∃ L : Unary.Strict (evenWeights k I) (evenWeights k J),
      Joined T .even (W:ℤ) (evenPoint T (((Cubic.selected A o T).geometry.family T).actual f))
        (evenPoint T (((Cubic.selected A o T).geometry.family T).actual (_root_.HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g))) ∧
      (d = true → ∃ p, Signed T R (((Cubic.selected A o T).geometry.family T).actual f) (((Cubic.selected A o T).geometry.family R).actual g)
        (W:ℤ) p ∧ downstairs p = L) := by
  have hw : 3 < W := by omega
  have leftLaw : ((Cubic.selected A o T).geometry.family T).A4 :=
    (Cubic.selected A o T).program.pure_a4_of_mc large (a.mc hw)
  exact (Cubic.selected A o T).geometry.cross_interval T R leftLaw cos large hf hg q

#print axioms palette_of_A5
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end
