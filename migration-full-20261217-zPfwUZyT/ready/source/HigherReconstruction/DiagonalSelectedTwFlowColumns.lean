import HigherReconstruction.DiagonalSelectedTwMixed
import HigherReconstruction.DiagonalSelectedTwFlowProjection
/-!
# The very same Koszul columns after extension
The columns remain adapted, with the same hyperbolic blocks, square,
omitted set and sparse residual dependence. Neither a second Morse
normalization nor a second choice of Koszul decomposition is made.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Transfer
open MvPowerSeries FormalSeriesPartial FormalCoordinateErasure FormalDiagonalHessian
open ContactDescent.Small DiagonalMixed Axis.Residual Axis.Residual.Small
open Axis.Hyper Axis.MatrixBar.FirstJet PointRecovery.Corner
variable {I J k h L : Type} [Field k] [Field h] [Field L]
  [Fintype I] [DecidableEq I] [Fintype J]
  (e : L →+* k) (ι : L →+* h)
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7600

omit [Fintype I] [DecidableEq I] in
theorem retains_zero (f : P L I) (eq : MvPowerSeries.map e f = 0) :
    MvPowerSeries.map ι f = 0 := by
  rw [show f = 0 from series_injective e (eq.trans (map_zero _).symm),map_zero]

omit [Fintype I] [DecidableEq I] in
theorem retains_X (f : P L I) (i : I) (eq : MvPowerSeries.map e f = X i) :
    MvPowerSeries.map ι f = X i := by
  rw [show f = X i from series_injective e (eq.trans (MvPowerSeries.map_X _ _).symm),
    MvPowerSeries.map_X]

variable [CharZero k] [CharZero h]

structure Marked (A : Split h I J) (b : I → P h I) (T : Finset I) : Prop where
  split : Splits A.potential b
  omitMax : Flow.Maximal T A.potential
  ad : Adapted T b
  blocks : Blocks T b A.y A.w
  layout : Layout blocks A.o
  normal : PointRecovery.Corner.Normal A.o A.y A.w b

variable (D : Split k I J) (f : P L I) (b : I → P L I)
    (hf : MvPowerSeries.map e f = D.regularSplit.potential)
    (hb : ContactDescent.Small.columns e b = D.normalized.cols)

include hb in
theorem transferred :
    Marked ((D.regularSplit.restored e f hf).change ι) (ContactDescent.Small.columns ι b) D.normalized.T := by
  have orig (i : I) : MvPowerSeries.map e (b i) = D.normalized.cols i := congrFun hb i
  have B : Blocks D.normalized.T (ContactDescent.Small.columns ι b) D.y D.w := by
    refine ⟨D.normalized.blocks.off,D.normalized.blocks.apart,D.normalized.blocks.inj,?_,?_⟩
    · intro j
      exact retains_X e ι _ _ ((orig _).trans (D.normalized.blocks.col j))
    · intro j
      exact retains_zero e ι _ ((orig _).trans (D.normalized.blocks.zero j))
  have G : Layout B D.o := by
    constructor
    · intro j q
      exact retains_X e ι _ _ ((orig j).trans (D.normalized.layout.square j q))
    · intro i hi j hj
      apply unchanged_erase e ι (f:=b j)
      rw [orig]
      exact D.normalized.layout.residual i hi j hj
  refine ⟨?_,?_,?_,B,G,?_⟩
  · rw [Split.changed_potential,Split.restored_potential,split_iff,← split_iff e,hf,hb]
    exact D.normalized.full_splits
  · rw [Split.changed_potential,Split.restored_potential]
    apply preserve e ι
    rw [hf]
    exact D.normalized.omitted
  · constructor
    · intro i hi
      exact retains_zero e ι _ ((orig i).trans (D.normalized.ad.1 i hi))
    · intro i hi j
      change coordDeriv (R:=h) i (MvPowerSeries.map ι (b j)) = 0
      rw [partial_map]
      apply retains_zero e ι
      rw [← partial_map,orig]
      exact D.normalized.ad.2 i hi j
  · constructor
    · intro j q
      exact ⟨(D.normalized.normal.square j q).1,1,one_ne_zero,
        (G.square j q).trans (one_smul _ _).symm⟩
    · intro j hy hw ho
      apply (adic_iff ι 2 (b j)).mpr
      apply (adic_iff e 2 (b j)).mp
      rw [orig]
      exact D.normalized.normal.high j hy hw ho

variable {A : Split h I J} {v : I → P h I} {T : Finset I} (a : Marked A v T)
def Marked.chart : Chart T v :=
  ⟨A.potential,a.split,Split.full_order A,a.ad,a.omitMax⟩
omit [CharZero h] in
include a in
theorem Marked.shape : Shape A.o (Set.range A.w) v :=
  ordinary_shape a.blocks a.normal a.chart.clean.2

#print axioms retains_zero
#print axioms retains_X
#print axioms transferred
#print axioms Marked.chart
#print axioms Marked.shape
end HigherReconstruction.Characteristic.K.HExt.Polar.Transfer
end
