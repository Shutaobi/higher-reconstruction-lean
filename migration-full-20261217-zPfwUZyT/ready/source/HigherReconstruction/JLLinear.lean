import HigherReconstruction.PeifferAngularGround

/-!
# Read the unary part of the actual chosen angular route
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe u v w z
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
variable {K : Type v} [Field K] [CharZero K] {A : Type w} {B : Type z}
    [Field A] [Field B]
    {T : Palette K ((E.split M).normalized.residual)}
    {S' : Palette K ((F.split M).normalized.residual)}
    (D : Family A T) (G : Family B S')
    {o : Labels (E.split M).normalized.residual} {W : ℕ}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500

namespace SingleTrace
variable {L N : Type u} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {P : Palette K L} {P' : Palette K N}
    (U : Family A P) (V : Family B P')
    {f : MvPowerSeries L K} {g : MvPowerSeries N K}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries L K)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries N K)^3)

/-- In odd parity it is the downstairs map of this particular route,
not a fresh witness selected after contact descent. -/
def linear : {d : Bool} → U.GraphRoute V f g d →
    Unary.Strict (evenWeights K L) (evenWeights K N)
  | false, q => ((U.source f hf).even_input (V.source g hg) q).even.toStrict
  | true, q => downstairs ((U.source f hf).odd_input (V.source g hg) q).odd.toStrict

theorem retained (a : U.A4) (b : V.A4) (cos : Graph.COS41.{v,max v u} K)
    {d : Bool} (q : U.GraphRoute V f g d) (dr : d = true → DRComponentInput K L)
    (large : 3*((Fintype.card L:ℤ)+1) < (W:ℤ)) :
    Linked P P' (U.actual f) (V.actual g) (W:ℤ) (linear U V hf hg q) ∧
      (d = true → ∃ l, Signed P P' (U.actual f) (V.actual g) (W:ℤ) l ∧
        downstairs l = linear U V hf hg q) := by
  cases d
  · exact ⟨bare_even U V a b hf hg cos q large,by simp⟩
  · have p := bare_odd U V a b hf hg cos q (dr rfl) large
    exact ⟨p.link,fun _ => ⟨_,p,rfl⟩⟩

#print axioms linear
#print axioms retained
end SingleTrace
end HigherReconstruction.ResidueDual.Node.Chart.Equation

