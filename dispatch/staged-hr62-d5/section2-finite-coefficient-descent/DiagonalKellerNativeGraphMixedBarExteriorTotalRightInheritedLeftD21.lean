import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! Right extra versus the literal exterior-left unary. The raw
operations act on different factors, and performing the left
unary first raises the true signed right phase from sigma to
sigma+1. The actual target and both old Hom maps are unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightExtra_leftChange21 {O : Type*} {O' : Type*} {X : Type*} {X' : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup O'] [Module k O']
    [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
    (f : O →ₗ[k] O') (g : X →ₗ[k] X') :
    (TensorProduct.map f (LinearMap.id : X' →ₗ[k] X')).comp
        (TensorProduct.map (LinearMap.id : O →ₗ[k] O) g) =
      (TensorProduct.map (LinearMap.id : O' →ₗ[k] O') g).comp (TensorProduct.map f (LinearMap.id : X →ₗ[k] X)) := by
  apply TensorProduct.ext'
  intro o x
  simp only [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply]

private theorem totalRightExtra_leftTwist21 {X : Type*} {Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) : (twist d f) x=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

theorem nativeKellerMixedBarExteriorTotalRightInheritedLeftD_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    let f₀ := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    let f₁ := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n-1) iH
    let iB := nativeKellerMixedBarExteriorRightExtraIndex21 b f₀.target
    nativeKellerMixedBarExteriorTotalRead21 F a b n f₁.target.inner f₁.target.leftDegree f₁.target.rightDegree
      (f₁.linear (s x))+
    nativeKellerMixedBarExteriorTotalRead21 F a b n iB.inner iB.leftDegree iB.rightDegree
      (nativeKellerMixedBarExteriorRightExtra21 F a b f₀.target.inner f₀.target.leftDegree f₀.target.rightDegree
        (f₀.linear x))=0 := by
  intro iH s f₀ f₁ iB
  let I := i.inner
  let I' := iH.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let d := nativeGraphKellerCellOutDegree21 I 0
  let σ := j+d
  let δ := (L.hom i.leftEnd a).d j
  let v₀ := nativeKellerMixedBarExteriorRightRawExtra21 F a b I j r
  let v₁ := nativeKellerMixedBarExteriorRightRawExtra21 F a b I (j+1) r
  let l₀ := nativeKellerMixedBarExteriorLeftOutsideD21 F a b I j r
  let l₁ := nativeKellerMixedBarExteriorLeftOutsideD21 F a b I' j 0
  let C := NativeGraphKellerCellInput21 F I'
  let R := (M.hom b b).X 0
  let ins := (TensorProduct.mk k C R).flip (M.id b)
  let tail := ins.comp (nativeKellerMixedLastBSplit21 F I b r).symm.toLinearMap
  let s' := nativeKellerMixedBarExteriorRightExtra21 F a b I (j+1) r
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n I' (j+1) 0
  let z := v₁ (l₀ x)
  have hRaw : l₁.comp v₀=v₁.comp l₀ := totalRightExtra_leftChange21 δ tail
  have hAfter : f₁.linear (s x)= -twist σ z := by
    change l₁ (-((twist σ v₀) x))=_
    calc
      _ = -(l₁ ((twist σ v₀) x)) := map_neg l₁ _
      _ = -(l₁ (twist σ (v₀ x))) := congrArg (fun y => -(l₁ y)) (totalRightExtra_leftTwist21 σ v₀ x)
      _ = -(twist σ (l₁ (v₀ x))) := congrArg Neg.neg (twist_map l₁ σ (v₀ x))
      _ = _ := congrArg (fun y => -twist σ y) (LinearMap.congr_fun hRaw x)
  have hBefore : s' (f₀.linear x)=twist σ z := by
    change -((twist ((j+1)+d) v₁) (l₀ x))=_
    have hd : (j+1)+d=σ+1 := by
      dsimp only [σ]
      omega
    calc
      _ = -twist ((j+1)+d) z :=
        congrArg Neg.neg (totalRightExtra_leftTwist21 ((j+1)+d) v₁ (l₀ x))
      _ = -twist (σ+1) z := congrArg (fun q : ℤ => -twist q z) hd
      _ = _ := by rw [twist_succ,neg_neg]
  change read (f₁.linear (s x))+read (s' (f₀.linear x))=0
  calc
    _ = read (-twist σ z)+read (twist σ z) := congrArg₂ (fun x y => read x+read y) hAfter hBefore
    _ = -(read (twist σ z))+read (twist σ z) := congrArg (fun y => y+read (twist σ z)) (map_neg read _)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedBarExteriorTotalRightInheritedLeftD_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
