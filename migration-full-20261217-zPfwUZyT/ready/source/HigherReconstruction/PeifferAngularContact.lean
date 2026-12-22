import HigherReconstruction.PeifferComplexGraph
import HigherReconstruction.HHAngularRoofMiddle
import HigherReconstruction.OddRoofPolyContact

/-! # The remaining §3.1 chart readout, with both arrows made explicit -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open LaurentRoof DiscChart.Weight PolyComparison
universe u v w z
variable {k : Type u} {I J : Type v} [Field k] [CharZero k]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {T : Palette k I} {R : Palette k J}
    {N : Graph.Network T} {Y : Graph.Network R}
    {o : Labels I} {W : ℕ}
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6500

/-- Exact endpoint matching for the coordinate-normalized potential.
The target need not be *equal* to the transferred array; it suffices
to give a component path from that very array to its actual Q readout. -/
structure EndpointRead (Q : PolyComparison.Comparison T o W)
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (N : Graph.Network T) (Y : Graph.Network R)
    (f : MvPowerSeries I k) (g : MvPowerSeries J k) : Prop where
  origin : Q.vertex (source f) = evenPoint T N
  target : Relation.EqvGen (Edge T .even (W:ℤ))
    (Unary.Taylor.transfer (Unary.Taylor.linear T.evenFrame R.evenFrame L) (evenPoint R Y))
    (Q.vertex (source (normalized L g)))

theorem Linked.read_contact
    {L : Unary.Strict (evenWeights k I) (evenWeights k J)}
    (p : Linked T R N Y (W:ℤ) L) (Q : PolyComparison.Comparison T o W)
    (inj : Function.Injective Q.pi₀)
    (h : EndpointRead Q L N Y f g)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3) :
    Characteristic.K.HExt.Polar.Contact f g := by
  have hW : 3 < W := by omega
  have Hf := source_point o hW hf
  have Hg := source_point o hW (normalized_order L hg)
  let join := p.2.2
  have path : Joined T .even (W:ℤ) (evenPoint T N) (Q.vertex (source (normalized L g))) :=
    ⟨join.1,Q.takes _ Hg,.trans _ _ _ join.2.2 h.target⟩
  apply manuscript_contact L (o:=o) (W:=W) (by omega)
  exact Q.reflects inj Hf Hg h.origin rfl path

variable {A : Type w} [Field A] {B : Type z} [Field B]
    (D : Family A T) (E : Family B R)

/-- `q` is literally the already chosen comparison from the common
countable source, not a fresh isomorphism with an independently chosen
linear part. In the odd case the recorded endpoint uses its downstairs
map. The correction in `bare_odd` preserves the original unary readout. -/
theorem graph_read_contact (Q : PolyComparison.Comparison T o W)
    (inj : Function.Injective Q.pi₀) (a : D.A4) (b : E.A4)
    (cos : Graph.COS41.{u,max u v} k) {e : Bool}
    (q : D.GraphRoute E f g e)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (dr : e = true → DRComponentInput k I)
    (read : ∀ L : Unary.Strict (evenWeights k I) (evenWeights k J),
      Linked T R (D.actual f) (E.actual g) (W:ℤ) L →
      EndpointRead Q L (D.actual f) (E.actual g) f g) :
    Characteristic.K.HExt.Polar.Contact f g := by
  obtain ⟨L,p,_⟩ := by_bare D E a b hf hg cos q dr large
  exact p.read_contact Q inj (read L p) large hf hg

#print axioms Linked.read_contact
#print axioms graph_read_contact
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof

