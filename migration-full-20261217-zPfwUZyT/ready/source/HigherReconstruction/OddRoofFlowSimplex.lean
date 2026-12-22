import HigherReconstruction.OddRoofFlowCurvature
/-! The completed Taylor operation on the actual MC one-simplexes,
with both endpoints. MC on vertices follows by constant paths. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


theorem source_residual {x y : LP k I} (z : Weight.Step o W x y) :
    residual o z.p = 0 ∧ velocity o z.p z.q = 0 := by
  constructor
  · funext t
    rw [residual,Weight.normalize_sum]
    funext s
    rw [Finset.sum_apply]
    exact z.master t s
  funext t
  change velocity o z.p z.q t = 0
  rw [velocity,sub_eq_zero]
  funext s
  simp only [Weight.mixed,Pi.smul_apply,Finset.sum_apply]
  exact z.gauge t s

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


theorem simplex (ext : DR214 P o W) (g : T.DG o) (z : Weight.Step o W x y) :
    MCInterval P .even (W:ℤ) (T.star x) (T.star y) (T.alpha z.p) (T.beta z.p z.q) := by
  have ha := Weight.stream_iff.mpr z.closed
  have hb := Weight.stream_iff.mpr z.field
  obtain ⟨hc,he⟩ := source_residual z
  have q := T.transport ext g ha hb hc he
  exact ⟨T.alpha_complete ha,T.beta_complete ha hb,by rw [start,z.initial],T.finish ha z.final,
    fun t => (q t).1,fun t => (q t).2⟩

theorem takes (ext : DR214 P o W) (g : T.DG o) (h : Weight.Point o W x) :
    MC P .even (W:ℤ) (T.star x) := by
  refine ⟨T.star_positive ((Weight.point_iff o _).mp h).1,?_⟩
  have z := T.simplex ext g (Weight.loop h)
  have e := z.curvature 0
  simp only [convBr,Nat.zero_add,sum_range_one,Nat.sub_zero,z.start] at e
  exact e

theorem edge (ext : DR214 P o W) (g : T.DG o) (z : Weight.Step o W x y) :
    Edge P .even (W:ℤ) (T.star x) (T.star y) :=
  ⟨T.takes ext g z.start,T.takes ext g z.finish,_,_,T.simplex ext g z⟩

def comparison (ext : DR214 P o W) (g : T.DG o) : Comparison P o W where
  vertex := T.star
  takes := fun _ => T.takes ext g
  edge := fun _ _ h k z => ⟨T.takes ext g h,T.takes ext g k,.rel _ _ (T.edge ext g z)⟩

theorem comparison_at (ext : DR214 P o W) (g : T.DG o) (x : LP k I) :
    (T.comparison ext g).vertex x = T.star x := rfl

#print axioms source_residual
#print axioms simplex
#print axioms takes
#print axioms edge
#print axioms comparison
#print axioms comparison_at
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
