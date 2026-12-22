import HigherReconstruction.OddRoofSmithGauge
import HigherReconstruction.OddRoofSmithSector
/-! Unlike an arbitrary comparison in the odd branch, an unfolded
Smith comparison yields a path inside fixed cochains before restriction.
This extra assertion uses a direct period-parity proof, not DR. -/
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

variable {M : ℤ} (c : Marked P m n)
  (s : P.Super (Smith.adjust P.g m)) (t : P.Super (Smith.adjust P.g n))

include s t in
theorem fixed_log (large : 3*((Fintype.card I:ℤ)+1) < M) :
    ∃ X, AnyOrbit.LogWitness P .fixed M (lift true P.g P.g 0 c.arrow.f) X := by
  obtain ⟨X,h⟩ := positive_log P c s t (j:=.odd) (by decide) large
  exact ⟨X,boost P c.arrow.parity h⟩

def rolled (m : Co k P.S) : Arrays P := lift true P.g P.g 1 m - (raw P .fixed).m

theorem rolled_restrict (sm : P.Super (Smith.adjust P.g m)) :
    restrict P (rolled P m) = lift false P.g P.g 1 m - mu₀ P := by
  rw [rolled,map_sub,determined P (lifted_base (grade P sm)),raw,d,dg₁_m,
    determined P (mu_base P)]

include c s t in
theorem fixed_interval (large : 3*((Fintype.card I:ℤ)+1) < M)
    (hm : m [] = 0) (hn : n [] = 0)
    (z : MC P .fixed M (rolled P m)) :
    ∃ X, AnyOrbit.LogWitness P .fixed M (lift true P.g P.g 0 c.arrow.f) X ∧
      MC P .fixed M (rolled P n) ∧
      MCInterval P .fixed M (rolled P m) (rolled P n)
        (Gauge.correction (raw P .fixed) X (lift true P.g P.g 1 m)) (Gauge.dt X) := by
  obtain ⟨X,h⟩ := fixed_log P c s t large
  exact ⟨X,h,AnyOrbit.gauge_edge P h (lift_zero hm true) (lift_zero hn true)
    (unfold_chain P c s t true) z⟩

include c s t in
theorem fixed_restrict_interval (large : 3*((Fintype.card I:ℤ)+1) < M)
    (hm : m [] = 0) (hn : n [] = 0)
    (z : MC P .fixed M (rolled P m)) :
    Edge P .fixed M (rolled P m) (rolled P n) ∧
    Edge P .even M (lift false P.g P.g 1 m - mu₀ P) (lift false P.g P.g 1 n - mu₀ P) := by
  obtain ⟨_,_,u,e⟩ := fixed_interval P c s t large hm hn z
  have path : Edge P .fixed M (rolled P m) (rolled P n) := ⟨z,u,_,_,e⟩
  refine ⟨path,?_⟩
  have r := map_edge P (literal_DR P M) path
  rwa [rolled_restrict P s,rolled_restrict P t] at r

#print axioms fixed_log
#print axioms rolled_restrict
#print axioms fixed_interval
#print axioms fixed_restrict_interval
end SmithMark
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
