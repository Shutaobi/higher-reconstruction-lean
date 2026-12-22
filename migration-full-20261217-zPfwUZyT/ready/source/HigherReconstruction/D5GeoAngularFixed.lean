import HigherReconstruction.HHAngularEdgeCompiler
/-! One fixed signed comparison for any residual pair with three variables
on the left, and one cutoff-independent normalization. The ZiGzag and
the bare array variants below use the same compiled angular geometry.
No assertion here that a Joined path implies contact, or that the paths
for different filtration parameters form a compatible family. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.DiagonalMixed
open HigherReconstruction.OddRoof.DiscChart
open LinearRoof Graph.Angular

namespace FixedComparison
universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I J : Type v} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {L : Type w} [Field L]
  (G : LaurentRoof.Edge.Geometry L k)
  (T : Palette k I) (R : Palette k J)
  {h : MvPowerSeries I k} {h' : MvPowerSeries J k}
  {b : I → MvPowerSeries I k} {b' : J → MvPowerSeries J k}
  (hc : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
  (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
  (e : (G.family T).A4) (e' : (G.family R).A4)
  (dr : DRComponentInput k I)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 10000

/-- The actual odd linear part acts, after the one prescribed normalization,
by the inverse square scalar times its own GL change of coordinates. -/
def AllCuts (h : MvPowerSeries I k) (h' : MvPowerSeries J k)
    (Z : Strict (oddWeights k I) (oddWeights k J)) : Prop :=
  let g := normalized (downstairs Z) h'
  g = ((lambda Z)⁻¹^2).val • changeVars (oddGL Z) h' ∧
  g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3 ∧
  Polar.Contact g h' ∧
  (Polar.Contact h g ↔ Polar.Contact h h') ∧
  ∀ n : ℤ, 13 ≤ n →
    Signed T R ((G.family T).actual h) ((G.family R).actual h') n Z ∧
    Joined T .even n (evenPoint T ((G.family T).actual h))
      (evenPoint T ((G.family T).actual g))

include hc' in
theorem normalize (Z : Strict (oddWeights k I) (oddWeights k J))
    (at_n : ∀ n : ℤ, 13 ≤ n →
      Signed T R ((G.family T).actual h) ((G.family R).actual h') n Z) :
    AllCuts G T R h h' Z :=
  ⟨signed_substitution Z h',normalized_order (downstairs Z) hc',
    normalized_contact (downstairs Z) h',normalized_contact_iff (downstairs Z),
    fun n hn => ⟨at_n n hn,G.signed Z (at_n n hn)⟩⟩

/-- The common theorem still needed after either of the two comparisons
is reflection of contact on the even, single-alphabet Joined component. -/
def Fails (h : MvPowerSeries I k) (g : MvPowerSeries I k) : Prop :=
  g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3 ∧
  ¬ Polar.Contact h g ∧
  ∀ n : ℤ, 13 ≤ n → Joined T .even n (evenPoint T ((G.family T).actual h))
    (evenPoint T ((G.family T).actual g))

theorem obstruction {Z : Strict (oddWeights k I) (oddWeights k J)}
    (a : AllCuts G T R h h' Z) (bad : ¬ Polar.Contact h h') :
    Fails G T h (normalized (downstairs Z) h') :=
  ⟨a.2.1,fun x => bad (a.2.2.2.1.mp x),fun n hn => (a.2.2.2.2 n hn).2⟩

omit [DecidableEq I] in
theorem arity_bound (three : Fintype.card I = 3) {n : ℤ} (large : 13 ≤ n) :
    3*((Fintype.card I:ℤ)+1) < n := by
  rw [three]
  exact lt_of_lt_of_le (by decide) large

end FixedComparison
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
