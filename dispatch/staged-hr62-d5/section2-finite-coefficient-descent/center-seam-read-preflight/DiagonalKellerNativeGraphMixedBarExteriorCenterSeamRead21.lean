import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeam21

/-! Exact pure read for the original P_F/B seam in TotalD, and
transport of a fixed exterior/side tensor through equality of its
middle degree. No comparison to a different module is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalCenterRightSeam_twistApply21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) : (twist d f) x=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private theorem totalCenterRightSeam_joinPhases21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (j d m : ℤ) (f : X →ₗ[k] Y) (z : X) :
    twist j (f (twist d (twist m z)))= f (twist (j+(d+m)) z) := by
  calc
    _ = f (twist j (twist d (twist m z))) := by
      let x := twist d (twist m z)
      change twist j (f x)=f (twist j x)
      by_cases h : j%2=0
      · simp only [twist,if_pos h]
      · simp only [twist,if_neg h,map_neg]
    _ = _ := congrArg f ((congrArg (twist j) (DiagonalRight.twist_sum d m z).symm).trans
      (DiagonalRight.twist_sum j (d+m) z).symm)

theorem nativeKellerMixedBarExteriorTotalRightSeam_pure21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L v)
    (z : (M.hom b₂ (F.obj c)).X m) (g : (M.hom b₁ b₂).X p)
    (y : nativeHochTensor31 M uB) (e : (M.hom b b₀).X r) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p uB⟩
    let f := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v uB m p
    let raw := nativeKellerMixedBarExteriorCarryInside21 F a b I f j r
    let q := o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] y))) ⊗ₜ[k] e)
    let gz := M.m (a:=b₁) (b:=b₂) (c:=F.obj c) (rfl : m+p=m+p) z g
    (twist j raw) q = nativeKellerMixedBarExteriorMiddleAt21 F a b f.target j r o x y e
      (twist (j+(nativeHochDeg31 v+m)) gz) := by
  intro I f raw q gz
  let P := nativeKellerMixedBarExteriorMiddleAt21 F a b f.target j r o x y e
  let d := nativeHochDeg31 v
  have hIn : f.linear (x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] y))) =
      x ⊗ₜ[k] (twist d (twist m gz) ⊗ₜ[k] y) :=
    nativeKellerMixedRightTensorAction_tmul21 F v uB x z g y
  have h : raw q=P (twist d (twist m gz)) := by
    change raw q=o ⊗ₜ[k] ((x ⊗ₜ[k] (twist d (twist m gz) ⊗ₜ[k] y)) ⊗ₜ[k] e)
    simp only [raw,q,nativeKellerMixedBarExteriorCarryInside21,TensorProduct.map_tmul,LinearMap.id_apply,hIn]
  exact (totalCenterRightSeam_twistApply21 j raw q).trans
    ((congrArg (twist j) h).trans (totalCenterRightSeam_joinPhases21 j d m P gz))

theorem nativeKellerMixedBarExteriorTotalRead_middleCast21 {c a₁ : S} {b₀ b₁ : T}
    (v : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ b₁) (n j r : ℤ)
    {m₀ m₁ : ℤ} (h : m₀=m₁)
    (o : (L.hom a₁ a).X j) (x : nativeHochTensor31 L v) (y : nativeHochTensor31 M uB)
    (e : (M.hom b b₀).X r) (z : (M.hom b₁ (F.obj c)).X m₀) :
    let I₀ : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,v,m₀,uB⟩
    let I₁ : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,v,m₁,uB⟩
    let z' := cast (congrArg (fun m : ℤ => (M.hom b₁ (F.obj c)).X m) h) z
    nativeKellerMixedBarExteriorTotalRead21 F a b n I₀ j r
      (nativeKellerMixedBarExteriorMiddleAt21 F a b I₀ j r o x y e z) =
    nativeKellerMixedBarExteriorTotalRead21 F a b n I₁ j r
      (nativeKellerMixedBarExteriorMiddleAt21 F a b I₁ j r o x y e z') := by
  cases h
  rfl

theorem nativeKellerMixedBarExterior_twistNegProductCast21 {b₀ b₁ b₂ : T} {p q n : ℤ}
    (h : p+q=n) (d : ℤ) (x : (M.hom b₁ b₂).X p) (y : (M.hom b₀ b₁).X q) :
    cast (congrArg (fun n : ℤ => (M.hom b₀ b₂).X n) h)
      (twist d (-(M.m (a:=b₀) (b:=b₁) (c:=b₂) (rfl : p+q=p+q) x y))) =
      twist d (-(M.m (a:=b₀) (b:=b₁) (c:=b₂) h x y)) := by
  cases h
  rfl

#print axioms nativeKellerMixedBarExteriorTotalRightSeam_pure21
#print axioms nativeKellerMixedBarExteriorTotalRead_middleCast21
#print axioms nativeKellerMixedBarExterior_twistNegProductCast21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
