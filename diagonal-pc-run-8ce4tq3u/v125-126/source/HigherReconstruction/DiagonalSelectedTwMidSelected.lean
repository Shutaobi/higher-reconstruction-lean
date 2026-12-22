import HigherReconstruction.DiagonalSelectedTwMidKernel
import HigherReconstruction.DiagonalSelectedTwPairedPath
import HigherReconstruction.OddRoofAnyGauge

/-! The actual odd morphism is made equivariant in the gauge torsor.
The corrected logarithm lives in the fixed Lie algebra, so the
restriction map can be applied directly to its MC path. -/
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

namespace DirectGauge
open Gauge Midpoint ContactFormal.BarLog
variable (P : Palette k I) {U V f : Arrays P} {M : ℤ}

theorem recenter (a : GaugeData P f)
    (h : Intertwines P f U V) (s : Fixed U) (t : Fixed V) :
    ∃ z : Arrays P, GaugeData P z ∧ Intertwines P z U V ∧
      BarTriangular.expand z * parity chargeQ = parity chargeQ * BarTriangular.expand z := by
  obtain ⟨H,sh,lo,eq,inv⟩ := fixed_gauge
    (shape_expand a.graded a.strict) (triangle P a) ⟨_,order_cap P⟩
    (show chargeQ (P.u,0) = 0 from rfl)
    (show BarTriangular.expand f * insertionBar (gr P) U = insertionBar (gr P) V * BarTriangular.expand f from h)
    (insertion_fixed (c:=chargeQ) (gr P) ((fixed_iff _).mp s)) (insertion_fixed (c:=chargeQ) (gr P) ((fixed_iff _).mp t))
  refine ⟨Characteristic.read H,⟨sh.graded,sh.strict,Midpoint.tangent lo⟩,?_,?_⟩
  · rw [Intertwines,read_expands sh.coal sh.empty]
    exact eq
  · rwa [read_expands sh.coal sh.empty]

theorem witness (a : GaugeData P f) (large : 3*((Fintype.card I:ℤ)+1) < M)
    (h : BarTriangular.expand f * parity chargeQ = parity chargeQ * BarTriangular.expand f) :
    AnyOrbit.LogWitness P .fixed M f (gaugeLog P f a) := by
  have r := log_positive P a large
  exact ⟨nilpotence P a,log_pack P a,⟨⟨r.1,
    mem_fixed.mpr ((fixed_iff _).mpr (read_invariant (log_commuting (nilpotence P a) h)))⟩,r.2⟩⟩

theorem actual (N : Graph.Network P) (a : GaugeData P f)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N)
    (h : Intertwines P f (operations P N true) V) (hv : V [] = 0) (fixed : Fixed V) :
    Joined P .fixed M (oddPoint P N) (V - mu₁ P) := by
  obtain ⟨z,ad,zd,zf⟩ := recenter P a h (network_fixed P N).1 fixed
  have w := witness P ad large zf
  have start : MC P .fixed M (operations P N true - (raw P .fixed).m) := by
    rw [raw,d,dg₁_m]
    exact (odd_MC_iff P N large).mpr (N.grade.square true s)
  have path := AnyOrbit.gauge_component P w (uncurved_graph P N true) hv zd start
  rw [raw,d,dg₁_m] at path
  exact path

#print axioms recenter
#print axioms witness
#print axioms actual
end DirectGauge
end Prism
end Taylor
end HigherReconstruction.OddRoof
end

/-! The selected strictified gauge descends at its original width. The
actual endpoints and the square of the odd period multiplier survive.
There is no component-comparison input in either parity branch. -/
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
    {F : List (E P) → Letters k (E R)}

theorem centered_signed
    (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
    (strict : HHBarMap.Strict (P.u,0) (R.u,0) F)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    Signed P R N Y M a.odd.toStrict := by
  let L := a.odd.toStrict
  obtain ⟨hg,he⟩ := adjustment P R N Y a strict
  have f : Joined P .fixed M (oddPoint P N)
      (Unary.Taylor.transfer (up L P R) (oddPoint R Y)) := by
    rw [transfer_odd_point]
    exact DirectGauge.actual P N hg large s he
      (transfer_uncurved L P R Y) (transfer_fixed L P R Y)
  have t := map_joined P (literal_DR P M) f
  rw [endpoint_restrict,transfer_points] at t
  refine ⟨same_GL L,squared_period L,(odd_formula L).2.2.2.1,?_,?_,
    transfer_points L P R Y,t⟩
  · rw [(even_formula (downstairs L)).2.2.2,squared_period,← inv_pow]
    simp [L,pow_two]
  · intro v
    rw [(even_formula (downstairs L)).2.1,same_GL]

variable (D : Family K P) (D' : Family K' R) (e : D.A4) (e' : D'.A4)
    (hc : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hc' : h' ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (cos : Graph.COS41.{u,max u v} k) {d : Bool}
include e e' hc hc' cos

theorem centered_odd (q : D.Cross D' h h' true)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    Signed P R (D.actual h) (D'.actual h') M
      ((D.source h hc).odd_input (D'.source h' hc') q).odd.toStrict := by
  obtain ⟨p,hp⟩ := D.strict_middle D' e e' cos q
  let a := (D.source h hc).odd_input (D'.source h' hc') p.arrow
  have eq := Graph.same_odd a ((D.source h hc).odd_input (D'.source h' hc') q) hp
  rw [← eq]
  exact centered_signed a p.strict large (D.square e h)

theorem centered_link (q : D.Cross D' h h' d)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    AngularLink D D' d M h h' := by
  cases d
  · exact ⟨_,bare_even D D' e e' hc hc' cos q large,by simp⟩
  · have p := centered_odd D D' e e' hc hc' cos q large
    exact ⟨_,p.link,fun _ => ⟨_,p,rfl⟩⟩

#print axioms centered_signed
#print axioms centered_odd
#print axioms centered_link
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
