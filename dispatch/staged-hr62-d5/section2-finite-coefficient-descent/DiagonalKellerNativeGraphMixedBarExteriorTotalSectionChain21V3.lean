import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalSection21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! The literal unit section is a chain map for the actual all-arity
total differential. At its original nil/nil shape neither outer product
nor seam is present. Both exterior unary rows vanish by the actual
closed units, leaving the unsuspended middle differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeKellerMixedBarExteriorTotalUnit_faces21 (n : ℤ) :
    let i := nativeKellerMixedBarExteriorTotalUnitIndex21 a b n
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      [nativeKellerMixedBarExteriorTotalLeftD21 F a b n i,
        nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
          (nativeKellerMixedInternalFaceMiddleD21 F i.inner),
        nativeKellerMixedBarExteriorTotalRightD21 F a b n i] :=
  rfl

theorem nativeKellerMixedBarExteriorTotalSection_chain21 (n : ℤ) (x : (M.hom b (F.obj a)).X n) :
    nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalSection21 F a b n x) =
      nativeKellerMixedBarExteriorTotalSection21 F a b (n+1) ((M.hom b (F.obj a)).d n x) := by
  let i := nativeKellerMixedBarExteriorTotalUnitIndex21 a b n
  let t := nativeKellerMixedBarExteriorTotalSectionCell21 F a b n x
  let dx := (M.hom b (F.obj a)).d n x
  let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
  let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
  let J := nativeKellerMixedInternalFaceMiddleD21 F i.inner
  let fM := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i J
  let l := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fL
  let m := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fM
  let r := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fR
  let O := (L.hom a a).X 0
  let R := (M.hom b b).X 0
  let α := nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit
  let β := nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit
  let q := α ⊗ₜ[k] (x ⊗ₜ[k] β)
  have hL₀ : fL.linear t=0 := by
    change nativeKellerMixedBarExteriorLeftOutsideD21 F a b i.inner 0 0
      (L.id a ⊗ₜ[k] (q ⊗ₜ[k] M.id b)) = 0
    exact (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b i.inner 0 0
      (L.id a) (q ⊗ₜ[k] M.id b)).trans (by
        change ((L.hom a a).d 0 (L.id a)) ⊗ₜ[k] (q ⊗ₜ[k] M.id b)=0
        rw [L.closed,TensorProduct.zero_tmul])
  have hL : l t=0 :=
    (congrArg (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fL.target) hL₀).trans (map_zero _)
  let raw := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b i.inner 0 0
  let e := 0+nativeGraphKellerCellOutDegree21 i.inner 0
  have hR₀ : raw t=0 :=
    (nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b i.inner 0 0
      (L.id a) q (M.id b)).trans (by
        change L.id a ⊗ₜ[k] (q ⊗ₜ[k] ((M.hom b b).d 0 (M.id b)))=0
        simp only [M.closed,TensorProduct.tmul_zero])
  have hR₁ : fR.linear t=0 := by
    change (twist e raw) t=0
    by_cases he : e%2=0
    · simpa only [twist,if_pos he] using hR₀
    · simp only [twist,if_neg he,LinearMap.neg_apply,hR₀,neg_zero]
  have hR : r t=0 :=
    (congrArg (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fR.target) hR₁).trans (map_zero _)
  have hmid : J.linear q=α ⊗ₜ[k] (dx ⊗ₜ[k] β) := by
    have h₀ : twist (nativeHochDeg31 (.nil a)) dx=dx := by
      change twist (0 : ℤ) dx=dx
      simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
    exact (nativeKellerMixedMiddleTensorD_pure21 F (.nil a) (.nil b) α x β).trans
      (congrArg (fun z => α ⊗ₜ[k] (z ⊗ₜ[k] β)) h₀)
  have hM₀ : fM.linear t=nativeKellerMixedBarExteriorTotalSectionCell21 F a b (n+1) dx := by
    let carry := nativeKellerMixedBarExteriorCarryInside21 F a b i.inner J 0 0
    change (twist (0 : ℤ) carry) (L.id a ⊗ₜ[k] (q ⊗ₜ[k] M.id b)) =
      L.id a ⊗ₜ[k] ((α ⊗ₜ[k] (dx ⊗ₜ[k] β)) ⊗ₜ[k] M.id b)
    rw [show twist (0 : ℤ) carry=carry by simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]]
    change TensorProduct.map (LinearMap.id : O →ₗ[k] O)
        (TensorProduct.map J.linear (LinearMap.id : R →ₗ[k] R)) (L.id a ⊗ₜ[k] (q ⊗ₜ[k] M.id b)) = _
    simp only [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun y => L.id a ⊗ₜ[k] (y ⊗ₜ[k] M.id b)) hmid
  have hM : m t=nativeKellerMixedBarExteriorTotalSection21 F a b (n+1) dx :=
    congrArg (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fM.target) hM₀
  have hs : nativeKellerMixedBarExteriorTotalDCell21 F a b n i t=l t+(m t+r t) := by
    unfold nativeKellerMixedBarExteriorTotalDCell21
    rw [nativeKellerMixedBarExteriorTotalUnit_faces21 F a b n]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,LinearMap.add_apply]
    rfl
  calc
    _ = nativeKellerMixedBarExteriorTotalDCell21 F a b n i t :=
      nativeKellerMixedBarExteriorTotalD_put21 F a b n i t
    _ = l t+(m t+r t) := hs
    _ = _ := by rw [hL,hM,hR,add_zero,zero_add]

theorem nativeKellerMixedBarExteriorTotalSectionD_comp21 (n : ℤ) :
    (nativeKellerMixedBarExteriorTotalD21 F a b n).comp (nativeKellerMixedBarExteriorTotalSection21 F a b n) =
      (nativeKellerMixedBarExteriorTotalSection21 F a b (n+1)).comp ((M.hom b (F.obj a)).d n) := by
  apply LinearMap.ext
  exact nativeKellerMixedBarExteriorTotalSection_chain21 F a b n

#print axioms nativeKellerMixedBarExteriorTotalSection_chain21
#print axioms nativeKellerMixedBarExteriorTotalSectionD_comp21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
