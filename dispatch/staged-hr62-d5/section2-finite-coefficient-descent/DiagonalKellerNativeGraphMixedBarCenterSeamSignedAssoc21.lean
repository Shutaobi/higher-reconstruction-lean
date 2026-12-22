import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! The actual shared middle-slot term in the two signed paths
through A/P_F and P_F/B. The two actions really meet at P_F;
this is graded graph associativity, with the two final degrees
made equal by the given addition witness, not disjointness. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem totalCenterSeams_oppose21 {X Y Z W : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    (α β : ℤ) (l₀ : X →ₗ[k] Y) (l₁ : Z →ₗ[k] W) (r₀ : X →ₗ[k] Z) (r₁ : Y →ₗ[k] W)
    (x : X) (h : r₁ (l₀ x)=l₁ (r₀ x)) :
    twist (β+1) (r₁ (twist α (-(l₀ x))))+twist α (-(l₁ (twist β (r₀ x))))=0 := by
  rw [twist_succ]
  by_cases ha : α%2=0 <;> by_cases hb : β%2=0 <;> simp [twist,ha,hb,h]

theorem nativeKellerMixedBarCenterSeam_signedAssoc21 {a₀ a₁ a₂ : S} {b₁ b₂ : T}
    (v : NativeHochShape31 S a₁ a₂) (j p m q : ℤ)
    (g : (L.hom a₀ a₁).X p) (z : (M.hom b₂ (F.obj a₀)).X m) (y : (M.hom b₁ b₂).X q) :
    let W := nativeHochShapeAppend31 v (.cons (z:=a₁) p (.nil a₀))
    let α := j+nativeHochDeg31 v
    let β := j+(nativeHochDeg31 W+m)
    let β' := j+(nativeHochDeg31 v+(p+m))
    let e : p+(m+q)=(p+m)+q := (add_assoc p m q).symm
    let l₀ := M.m (a:=b₂) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+m=p+m) (F.push a₀ a₁ p g)
    let l₁ := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) e (F.push a₀ a₁ p g)
    let r₀ := (M.m (a:=b₁) (b:=b₂) (c:=F.obj a₀) (rfl : m+q=m+q)).flip y
    let r₁ := (M.m (a:=b₁) (b:=b₂) (c:=F.obj a₁) (rfl : (p+m)+q=(p+m)+q)).flip y
    twist β' (r₁ (twist α (-(l₀ z))))+twist α (-(l₁ (twist β (r₀ z))))=0 := by
  intro W α β β' e l₀ l₁ r₀ r₁
  have hRaw : r₁ (l₀ z)=l₁ (r₀ z) := by
    exact Table.Graph.assoc F (A:=Sum.inr b₁) (B:=Sum.inr b₂) (C:=Sum.inl a₀) (D:=Sum.inl a₁)
      (rfl : p+m=p+m) (rfl : (p+m)+q=(p+m)+q) g z y
  have hβ : β'=β+1 := by
    change j+(nativeHochDeg31 v+(p+m)) =
      (j+(nativeHochDeg31 (nativeHochShapeAppend31 v (.cons (z:=a₁) p (.nil a₀)))+m))+1
    rw [nativeHochShapeAppend_deg31]
    change j+(nativeHochDeg31 v+(p+m)) = (j+((nativeHochDeg31 v+(p-1+0))+m))+1
    omega
  calc
    _ = twist (β+1) (r₁ (twist α (-(l₀ z))))+twist α (-(l₁ (twist β (r₀ z)))) :=
      congrArg (fun d : ℤ => twist d (r₁ (twist α (-(l₀ z))))+twist α (-(l₁ (twist β (r₀ z))))) hβ
    _ = _ := totalCenterSeams_oppose21 α β l₀ l₁ r₀ r₁ z hRaw

#print axioms nativeKellerMixedBarCenterSeam_signedAssoc21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
