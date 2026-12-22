import HigherReconstruction.DiagonalKellerNativeGraphMixedBarOneStage21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarOneAugZero21

/-! The original arity-one horizontal boundary lands in the kernel
of the original augmentation over the actual finite-support sum.
All regrading is the same total-degree transport as in the stage. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem zeroAug_transport_kills21 {m n : ℤ} (e : m=n)
    (x : NativeKellerMixedBarZero21 F a b m) (h : nativeKellerMixedBarZeroAug21 F a b m x=0) :
    nativeKellerMixedBarZeroAug21 F a b n (nativeKellerMixedBarZeroDegreeTransport21 F a b e x)=0 := by
  cases e
  exact h

theorem nativeKellerMixedBarZeroAug_oneStage21 (n : ℤ) :
    (nativeKellerMixedBarZeroAug21 F a b n).comp (nativeKellerMixedBarOneStageBoundary21 F a b n)=0 := by
  let aug := nativeKellerMixedBarZeroAug21 F a b n
  let left := nativeKellerMixedBarLeftOneStageBoundary21 F a b n
  let right := nativeKellerMixedBarRightOneStageBoundary21 F a b n
  have hL : aug.comp left=0 := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    let f := nativeKellerMixedBarLeftOneAtBoundary21 F a b n
    change aug (left (DirectSum.lof k (NativeKellerMixedBarOneStageIndex21 S T S n)
      (fun j => NativeKellerMixedBarLeftOneCell21 F a b j.base j.cut j.internalDegree) i x))=0
    have hx : nativeKellerMixedBarZeroAug21 F a b (i.baseDegree+i.internalDegree)
        (nativeKellerMixedBarLeftOneBoundaryLM21 F a b i.base i.cut i.internalDegree x)=0 :=
      LinearMap.congr_fun (nativeKellerMixedBarZeroAug_leftOneLinear21 F a b i.base i.cut i.internalDegree) x
    exact (congrArg aug (DirectSum.toModule_lof k (φ:=f) i x)).trans
      (zeroAug_transport_kills21 F a b i.total_eq _ hx)
  have hR : aug.comp right=0 := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    let f := nativeKellerMixedBarRightOneAtBoundary21 F a b n
    change aug (right (DirectSum.lof k (NativeKellerMixedBarOneStageIndex21 S T T n)
      (fun j => NativeKellerMixedBarRightOneCell21 F a b j.base j.cut j.internalDegree) i x))=0
    have hx : nativeKellerMixedBarZeroAug21 F a b (i.baseDegree+i.internalDegree)
        (nativeKellerMixedBarRightOneBoundaryLM21 F a b i.base i.cut i.internalDegree x)=0 :=
      LinearMap.congr_fun (nativeKellerMixedBarZeroAug_rightOneLinear21 F a b i.base i.cut i.internalDegree) x
    exact (congrArg aug (DirectSum.toModule_lof k (φ:=f) i x)).trans
      (zeroAug_transport_kills21 F a b i.total_eq _ hx)
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change aug (left x+right y)=0
  have hx : aug (left x)=0 := LinearMap.congr_fun hL x
  have hy : aug (right y)=0 := LinearMap.congr_fun hR y
  rw [map_add,hx,hy,add_zero]

theorem nativeKellerMixedBarOneStageRange_le_ker21 (n : ℤ) :
    LinearMap.range (nativeKellerMixedBarOneStageBoundary21 F a b n) ≤
      LinearMap.ker (nativeKellerMixedBarZeroAug21 F a b n) := by
  rintro _ ⟨x,rfl⟩
  exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (nativeKellerMixedBarZeroAug_oneStage21 F a b n) x)

#print axioms nativeKellerMixedBarZeroAug_oneStage21
#print axioms nativeKellerMixedBarOneStageRange_le_ker21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
