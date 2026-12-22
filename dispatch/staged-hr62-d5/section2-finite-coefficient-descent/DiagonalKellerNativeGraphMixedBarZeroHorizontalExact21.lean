import HigherReconstruction.DiagonalKellerNativeGraphMixedBarOneStageAugZero21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroOneStageDefect21

/-! Exactness at arity zero in each original unsuspended total
degree: the image of the actual (1,0)/(0,1) horizontal boundary is
the kernel of the original augmentation. This is not full bar
acyclicity or a comparison of completed products. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarOneStageRange_eq_ker21 (n : ℤ) :
    LinearMap.range (nativeKellerMixedBarOneStageBoundary21 F a b n) =
      LinearMap.ker (nativeKellerMixedBarZeroAug21 F a b n) := by
  apply le_antisymm (nativeKellerMixedBarOneStageRange_le_ker21 F a b n)
  intro z hz
  have h := nativeKellerMixedBarZero_defect_memRange21 F a b n z
  rw [LinearMap.mem_ker.mp hz,map_zero,sub_zero] at h
  exact h

#print axioms nativeKellerMixedBarOneStageRange_eq_ker21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
