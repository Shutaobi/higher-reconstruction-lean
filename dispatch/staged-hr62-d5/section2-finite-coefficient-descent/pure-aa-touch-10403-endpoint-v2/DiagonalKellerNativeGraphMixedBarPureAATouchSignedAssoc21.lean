import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! The overlapping two-merge pure A/A relation on three adjacent
homogeneous letters. It is the native associative face identity
with the two suspended prefix phases, compared in the same
literal output degree. No exterior product or P_F seam enters. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

private theorem pureAATouch_sign21 {X Y Z W : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    (α β : ℤ) (l₀ : X →ₗ[k] Y) (l₁ : Z →ₗ[k] W)
    (r₀ : X →ₗ[k] Z) (r₁ : Y →ₗ[k] W) (x : X)
    (h : r₁ (l₀ x)=l₁ (r₀ x)) :
    twist (β+1) (r₁ (twist α (l₀ x)))+twist α (l₁ (twist β (r₀ x)))=0 := by
  rw [twist_succ]
  by_cases ha : α%2=0 <;> by_cases hb : β%2=0 <;> simp [twist,ha,hb,h]

include F in
theorem nativeKellerMixedPureAATouch_signedAssoc21 {a₀ a₁ a₂ a₃ : S} (d p q r : ℤ)
    (x : (L.hom a₂ a₃).X p) (y : (L.hom a₁ a₂).X q) (z : (L.hom a₀ a₁).X r) :
    let α := d+(p-1)
    let β := d+(p-1)+(q-1)
    let β' := d+(p+q-1)
    let e : p+(q+r)=(p+q)+r := (add_assoc p q r).symm
    let l₀ := L.m (a:=a₁) (b:=a₂) (c:=a₃) (rfl : p+q=p+q) x
    let l₁ := L.m (a:=a₀) (b:=a₂) (c:=a₃) e x
    let r₀ := (L.m (a:=a₀) (b:=a₁) (c:=a₂) (rfl : q+r=q+r)).flip z
    let r₁ := (L.m (a:=a₀) (b:=a₁) (c:=a₃) (rfl : (p+q)+r=(p+q)+r)).flip z
    twist β' (r₁ (twist α (l₀ y)))+twist α (l₁ (twist β (r₀ y)))=0 := by
  intro α β β' e l₀ l₁ r₀ r₁
  have hRaw : r₁ (l₀ y)=l₁ (r₀ y) :=
    Table.Graph.assoc F (A:=Sum.inl a₀) (B:=Sum.inl a₁) (C:=Sum.inl a₂) (D:=Sum.inl a₃)
      (rfl : p+q=p+q) (rfl : (p+q)+r=(p+q)+r) x y z
  have hβ : β'=β+1 := by
    change d+(p+q-1)=(d+(p-1)+(q-1))+1
    omega
  exact (congrArg (fun t : ℤ => twist t (r₁ (twist α (l₀ y)))+twist α (l₁ (twist β (r₀ y)))) hβ).trans
    (pureAATouch_sign21 α β l₀ l₁ r₀ r₁ y hRaw)

#print axioms nativeKellerMixedPureAATouch_signedAssoc21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
