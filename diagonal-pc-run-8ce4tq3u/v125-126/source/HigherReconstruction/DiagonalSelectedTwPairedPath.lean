import HigherReconstruction.DiagonalSelectedTwGaugeBefore
/-!
# A single cut at the selected palette, width and transferred odd vertex
No claim about maps on any other palette or on every filtered
Lie map. For even parity no change of presentation is needed.
-/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
universe u v z z'
variable {k : Type u} {I J : Type v} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
set_option maxHeartbeats 1250000
namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
set_option maxRecDepth 5700
set_option synthInstance.maxHeartbeats 190000

namespace LinearRoof
open Graph.Angular DiagonalMixed
variable {K : Type z} [Field K] {K' : Type z'} [Field K']
    {P : Palette k I} {R : Palette k J} {M : ℤ}
    {N : Graph.Network P} {Y : Graph.Network R}
    {h : MvPowerSeries I k} {h' : MvPowerSeries J k}

def Prior (P : Palette k I) (R : Palette k J)
    (N : Graph.Network P) (Y : Graph.Network R) (M : ℤ) (d : Bool) : Prop :=
  match d with
  | false => ∃ L, Linked P R N Y M L
  | true => ∃ L, BeforeOdd P R N Y M L

def StepDown (P : Palette k I) (M : ℤ) : Prop :=
  ∀ x y : Arrays P, MC P .fixed M x → MC P .fixed M y →
    Joined P .odd M x y → Joined P .even M (restrict P x) (restrict P y)

theorem Prior.descend {d : Bool} (b : Prior P R N Y M d)
    (step : d = true → StepDown P M) :
    ∃ L, Linked P R N Y M L := by
  cases d with
  | false => exact b
  | true =>
    obtain ⟨L,g,t,w⟩ := b
    have e := step rfl _ _ g t w
    rw [endpoint_restrict,transfer_points] at e
    exact ⟨downstairs L,(even_formula (downstairs L)).2.2.2,
      (even_formula (downstairs L)).2.1,e⟩

variable (D : Family K P) (D' : Family K' R) (e : D.A4) (e' : D'.A4)
    (hc : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (cos : Graph.COS41.{u,max u v} k) {d : Bool}
include e e' hc hc' cos in
theorem prior (q : D.Cross D' h h' d)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    Prior P R (D.actual h) (D'.actual h') M d := by
  cases d with
  | false => exact ⟨_,bare_even D D' e e' hc hc' cos q large⟩
  | true =>
    obtain ⟨p,hp⟩ := D.strict_middle D' e e' cos q
    let a := (D.source h hc).odd_input (D'.source h' hc') p.arrow
    have eq := Graph.same_odd a ((D.source h hc).odd_input (D'.source h' hc') q) hp
    refine ⟨((D.source h hc).odd_input (D'.source h' hc') q).odd.toStrict,?_⟩
    rw [← eq]
    exact before_odd P R (D.actual h) (D'.actual h') a p.strict large (D.square e h)

#print axioms Prior.descend
#print axioms prior
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
