import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! Mixed left/right exterior unary paths in the square of the actual
exterior total. They have the same target cell and the same unsigned
tensor. The right phase changes by one exactly when the left
exterior unary has acted first. No other two-step paths are claimed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalOutsideSquare_twistApply21 {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (d : ℤ) (f : V →ₗ[k] W) (x : V) :
    (twist d f) x=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

theorem nativeKellerMixedBarExteriorTotalOutsideD_cross21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let fLR := nativeKellerMixedBarExteriorTotalRightD21 F a b (n+1) fL.target
    let fRL := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) fR.target
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR).comp fL.linear +
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL).comp fR.linear=0 := by
  intro fL fR fLR fRL
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT x bT y w
  let j := i.leftDegree
  let r := i.rightDegree
  let C := i.inner
  let z : NativeGraphKellerCellInput21 F C :=
    nativeHochPureTensor31 (L:=L) C.aPrefix aT ⊗ₜ[k]
      (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) C.bSuffix bT)
  let o' := (L.hom i.leftEnd a).d j o
  let y' := (M.hom b i.rightEnd).d r y
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fLR.target
  let v : NativeKellerMixedBarGradedExteriorCell21 F a b ((n+1)+1) fLR.target :=
    o' ⊗ₜ[k] (z ⊗ₜ[k] y')
  let σ := j+nativeGraphKellerCellOutDegree21 C 0
  let τ := (j+1)+nativeGraphKellerCellOutDegree21 C 0
  let raw₀ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b C j r
  let raw₁ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b C (j+1) r
  have hL : fL.linear w=o' ⊗ₜ[k] (z ⊗ₜ[k] y) :=
    nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b C j r o (z ⊗ₜ[k] y)
  have hR₁ : raw₁ (o' ⊗ₜ[k] (z ⊗ₜ[k] y))=v :=
    nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b C (j+1) r o' z y
  have hLR : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR (fL.linear w)=twist τ (put v) := by
    change put ((twist τ raw₁) (fL.linear w))=_
    rw [totalOutsideSquare_twistApply21,twist_map,hL,hR₁]
  have hR₀ : raw₀ w=o ⊗ₜ[k] (z ⊗ₜ[k] y') :=
    nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b C j r o z y
  let afterL := put.comp fRL.linear
  have hL₁ : afterL (o ⊗ₜ[k] (z ⊗ₜ[k] y'))=put v :=
    congrArg put (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b C j (r+1) o (z ⊗ₜ[k] y'))
  have hRL : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL (fR.linear w)=twist σ (put v) := by
    change afterL ((twist σ raw₀) w)=_
    rw [totalOutsideSquare_twistApply21,twist_map,hR₀,hL₁]
  have hp : τ=σ+1 := by
    dsimp only [τ,σ]
    omega
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR (fL.linear w)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL (fR.linear w)=0
  rw [hLR,hRL,hp,twist_succ]
  exact neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorTotalOutsideD_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
