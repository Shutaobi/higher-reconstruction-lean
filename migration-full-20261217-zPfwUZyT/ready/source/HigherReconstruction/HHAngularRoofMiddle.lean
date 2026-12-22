import HigherReconstruction.HHAngularRoofGeometry
import HigherReconstruction.HHBarUnmarkMiddle
import HigherReconstruction.HHBarUnmarkFirst
/-! Countable descent gives an unmarked route, without strict units.
COS 4.1 enters only through the uniform statement Graph.COS41. After
strictification the GL and scalar are still the ones of that very route. -/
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
namespace LinearRoof
open Graph.Angular DiagonalMixed
variable {K : Type z} [Field K] {K' : Type z'} [Field K']
    {T : Palette k I} {R : Palette k J}
    (D : Family K T) (D' : Family K' R)
    {h : MvPowerSeries I k} {h' : MvPowerSeries J k}
    {b : I → MvPowerSeries I k} {b' : J → MvPowerSeries J k}
    (e : D.A4) (e' : D'.A4)
    (hc : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    {d : Bool} {M : ℤ}
variable (cos : Graph.COS41.{u,max u v} k)
include e e' hc hc' cos

theorem bare_even (q : D.Cross D' h h' false)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    Linked T R (D.actual h) (D'.actual h') M
      ((D.source h hc).even_input (D'.source h' hc') q).even.toStrict := by
  obtain ⟨p,hp⟩ := D.strict_middle D' e e' cos q
  let a := (D.source h hc).even_input (D'.source h' hc') p.arrow
  have eq := Graph.same_even a ((D.source h hc).even_input (D'.source h' hc') q) hp
  rw [← eq]
  exact even_comparison T R (D.actual h) (D'.actual h') a p.strict large (D.square e h)

theorem bare_odd (q : D.Cross D' h h' true)
    (dr : DRComponentInput k I) (large : 3*((Fintype.card I:ℤ)+1) < M) :
    Signed T R (D.actual h) (D'.actual h') M
      ((D.source h hc).odd_input (D'.source h' hc') q).odd.toStrict := by
  obtain ⟨p,hp⟩ := D.strict_middle D' e e' cos q
  let a := (D.source h hc).odd_input (D'.source h' hc') p.arrow
  have eq := Graph.same_odd a ((D.source h hc).odd_input (D'.source h' hc') q) hp
  rw [← eq]
  exact signed_comparison T R (D.actual h) (D'.actual h') a p.strict dr large (D.square e h)

theorem by_bare (q : D.Cross D' h h' d)
    (dr : d = true → DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    AngularLink D D' d M h h' := by
  cases d
  · exact ⟨_,bare_even D D' e e' hc hc' cos q large,by simp⟩
  · have p := bare_odd D D' e e' hc hc' cos q (dr rfl) large
    exact ⟨_,p.link,fun _ => ⟨_,p,rfl⟩⟩

#print axioms bare_even
#print axioms bare_odd
#print axioms by_bare
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
