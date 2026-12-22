import HigherReconstruction.OddRoofSmithUnary
import HigherReconstruction.OddRoofSmithSuper
/-! A marked Smith arrow produces a positive logarithm and an actual
polynomial-form gauge interval. The same construction works for the
ordinary even and the ordinary odd Hochschild algebras. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace SmithMark
variable [CharZero k]
variable (P : Palette k I) {m n : Co k P.S}

variable {M : ℤ} {j : Side} (c : Marked P m n)
  (s : P.Super (Smith.adjust P.g m)) (t : P.Super (Smith.adjust P.g n))

include s t in
theorem positive_log (ordinary : j ≠ .fixed) (large : 3*((Fintype.card I:ℤ)+1) < M) :
    ∃ X, AnyOrbit.LogWitness P j M (lift j.parity P.g P.g 0 c.arrow.f) X :=
  AnyOrbit.construct P ordinary (c.arrow.parity.grade j.parity) (lift_unit P c j.parity)
    (unfolded_tangent P c s t j.parity) large

include s t in
theorem positive_gauge (ordinary : j ≠ .fixed) (large : 3*((Fintype.card I:ℤ)+1) < M)
    (hm : m [] = 0) (hn : n [] = 0)
    (z : MC P j M (lift j.parity P.g P.g 1 m - (raw P j).m)) :
    let U := lift j.parity P.g P.g 1 m
    let V := lift j.parity P.g P.g 1 n
    ∃ X, AnyOrbit.LogWitness P j M (lift j.parity P.g P.g 0 c.arrow.f) X ∧
      MC P j M (V - (raw P j).m) ∧
      MCInterval P j M (U - (raw P j).m) (V - (raw P j).m)
        (Gauge.correction (raw P j) X U) (Gauge.dt X) := by
  obtain ⟨X,h⟩ := positive_log P c s t ordinary large
  exact ⟨X,h,AnyOrbit.gauge_edge P h (lift_zero hm j.parity) (lift_zero hn j.parity)
    (unfold_chain P c s t j.parity) z⟩

include c s t in
theorem marked_component (ordinary : j ≠ .fixed) (large : 3*((Fintype.card I:ℤ)+1) < M)
    (hm : m [] = 0) (hn : n [] = 0)
    (z : MC P j M (lift j.parity P.g P.g 1 m - (raw P j).m)) :
    Joined P j M (lift j.parity P.g P.g 1 m - (raw P j).m)
      (lift j.parity P.g P.g 1 n - (raw P j).m) :=
  AnyOrbit.from_map P ordinary (c.arrow.parity.grade j.parity) (lift_unit P c j.parity)
    (unfolded_tangent P c s t j.parity) large (lift_zero hm j.parity) (lift_zero hn j.parity)
    (unfold_chain P c s t j.parity) z

theorem from_same_disc (smith : Corollary310 P) (ordinary : j ≠ .fixed)
    (large : 3*((Fintype.card I:ℤ)+1) < M)
    (hm : m [] = 0) (hn : n [] = 0)
    (sm : P.Super (Smith.adjust P.g m)) (sn : P.Super (Smith.adjust P.g n))
    {h : MvPowerSeries I k} (h₂ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2)
    (pm : P.Potential (Smith.adjust P.g m) h) (pn : P.Potential (Smith.adjust P.g n) h)
    (z : MC P j M (lift j.parity P.g P.g 1 m - (raw P j).m)) :
    Joined P j M (lift j.parity P.g P.g 1 m - (raw P j).m)
      (lift j.parity P.g P.g 1 n - (raw P j).m) := by
  obtain ⟨cmp⟩ := smith m n h h₂ hm hn sm sn pm pn
  exact marked_component P cmp sm sn ordinary large hm hn z

#print axioms positive_log
#print axioms positive_gauge
#print axioms marked_component
#print axioms from_same_disc
end SmithMark
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
