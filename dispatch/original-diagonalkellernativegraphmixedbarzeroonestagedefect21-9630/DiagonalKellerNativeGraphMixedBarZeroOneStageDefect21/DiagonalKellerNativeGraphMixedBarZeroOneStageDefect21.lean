import HigherReconstruction.DiagonalKellerNativeGraphMixedBarOneStage21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroUnitsBoundary21

/-! The actual augmentation defect z - section(aug z) is in the
actual one-stage boundary image. A pure tensor has the two explicit
unit-insertion lifts. Finite direct sums and tensor induction extend
this same conclusion without a completion or infinite-support move. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarZeroPure_defect_memRange21 (n : ℤ)
    (i : NativeKellerMixedBarZeroIndex21 S T n)
    (uA : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (uB : (M.hom b i.cutB).X i.rightDegree) :
    let z := nativeKellerMixedBarZeroPure21 F a b n i uA x uB
    z-nativeKellerMixedBarZeroSection21 F a b n (nativeKellerMixedBarZeroAug21 F a b n z) ∈
      LinearMap.range (nativeKellerMixedBarOneStageBoundary21 F a b n) := by
  let q := i.leftDegree+i.middleDegree
  let eL : i.innerDegree+i.leftDegree=n := (add_comm i.innerDegree i.leftDegree).trans i.outer_eq
  let eR : q+i.rightDegree=n := (add_assoc i.leftDegree i.middleDegree i.rightDegree).trans
    ((congrArg (fun s : ℤ => i.leftDegree+s) i.inner_eq).trans i.outer_eq)
  let iL : NativeKellerMixedBarOneStageIndex21 S T S n :=
    ⟨i.innerDegree,nativeKellerMixedBarZeroLeftUnitSeedIndex21 a i,i.cutA,i.leftDegree,eL⟩
  let iR : NativeKellerMixedBarOneStageIndex21 S T T n :=
    ⟨q,nativeKellerMixedBarZeroUnitIndex21 a b q,i.cutB,i.rightDegree,eR⟩
  let y := times F (A:=Sum.inr i.cutB) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
    (rfl : i.leftDegree+i.middleDegree=q) uA x
  let tL : NativeKellerMixedBarLeftOneCell21 F a b iL.base iL.cut iL.internalDegree :=
    L.id a ⊗ₜ[k] (uA ⊗ₜ[k] (x ⊗ₜ[k] uB))
  let tR : NativeKellerMixedBarRightOneCell21 F a b iR.base iR.cut iR.internalDegree :=
    L.id a ⊗ₜ[k] (y ⊗ₜ[k] (uB ⊗ₜ[k] M.id b))
  let l := DirectSum.lof k (NativeKellerMixedBarOneStageIndex21 S T S n)
    (fun j => NativeKellerMixedBarLeftOneCell21 F a b j.base j.cut j.internalDegree) iL tL
  let r := DirectSum.lof k (NativeKellerMixedBarOneStageIndex21 S T T n)
    (fun j => NativeKellerMixedBarRightOneCell21 F a b j.base j.cut j.internalDegree) iR tR
  let V := NativeKellerMixedBarZero21 F a b
  have hL := nativeKellerMixedBarLeftOneBoundaryLM_pure21 F a b iL.base iL.cut iL.internalDegree
    (L.id a) uA x uB
  have hR := nativeKellerMixedBarRightOneBoundaryLM_pure21 F a b iR.base iR.cut iR.internalDegree
    (L.id a) y uB (M.id b)
  refine ⟨(l,r),?_⟩
  exact (nativeKellerMixedBarOneStageBoundary_lof21 F a b n iL iR tL tR).trans
    ((congrArg₂ (fun s t : V n => s+t) (congrArg (cast (congrArg V eL)) hL)
      (congrArg (cast (congrArg V eR)) hR)).trans
      (nativeKellerMixedBarZeroUnits_boundary_pure21 F a b n i uA x uB))

theorem nativeKellerMixedBarZero_defect_memRange21 (n : ℤ) (z : NativeKellerMixedBarZero21 F a b n) :
    z-nativeKellerMixedBarZeroSection21 F a b n (nativeKellerMixedBarZeroAug21 F a b n z) ∈
      LinearMap.range (nativeKellerMixedBarOneStageBoundary21 F a b n) := by
  let V := NativeKellerMixedBarZero21 F a b n
  let P : Submodule k V := LinearMap.range (nativeKellerMixedBarOneStageBoundary21 F a b n)
  let defect : V →ₗ[k] V :=
    LinearMap.id - (nativeKellerMixedBarZeroSection21 F a b n).comp (nativeKellerMixedBarZeroAug21 F a b n)
  have h : P.mkQ.comp defect=0 := by
    apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro uA y
    simp only [LinearMap.comp_apply,LinearMap.zero_apply]
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | tmul x uB =>
        change P.mkQ (defect (nativeKellerMixedBarZeroPure21 F a b n i uA x uB))=0
        exact (Submodule.Quotient.mk_eq_zero P).mpr
          (nativeKellerMixedBarZeroPure_defect_memRange21 F a b n i uA x uB)
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz,add_zero]
  exact (Submodule.Quotient.mk_eq_zero P).mp (LinearMap.congr_fun h z)

#print axioms nativeKellerMixedBarZeroPure_defect_memRange21
#print axioms nativeKellerMixedBarZero_defect_memRange21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
