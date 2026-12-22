import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! Three actual B arrows and the native signed associator. The
right Table M and the original graph F are used on all four B
vertices. The incoming phase will be deg(A)+deg(P) at the head. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

include F in
theorem nativeKellerMixedPureBBTouch_signedAssoc21 {b₀ b₁ b₂ b₃ : T} (d p q r : ℤ)
    (x : (M.hom b₂ b₃).X p) (y : (M.hom b₁ b₂).X q) (z : (M.hom b₀ b₁).X r) :
    let α := d+(p-1)
    let β := d+(p-1)+(q-1)
    let β' := d+(p+q-1)
    let e : p+(q+r)=(p+q)+r := (add_assoc p q r).symm
    let L₀ := M.m (a:=b₁) (b:=b₂) (c:=b₃) (rfl : p+q=p+q) x
    let L₁ := M.m (a:=b₀) (b:=b₂) (c:=b₃) e x
    let R₀ := (M.m (a:=b₀) (b:=b₁) (c:=b₂) (rfl : q+r=q+r)).flip z
    let R₁ := (M.m (a:=b₀) (b:=b₁) (c:=b₃) (rfl : (p+q)+r=(p+q)+r)).flip z
    twist β' (R₁ (twist α (L₀ y)))+twist α (L₁ (twist β (R₀ y)))=0 := by
  intro α β β' e L₀ L₁ R₀ R₁
  have hRaw : R₁ (L₀ y)=L₁ (R₀ y) :=
    Table.Graph.assoc F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inr b₂) (D:=Sum.inr b₃)
      (rfl : p+q=p+q) (rfl : (p+q)+r=(p+q)+r) x y z
  have hβ : β'=β+1 := by
    change d+(p+q-1)=(d+(p-1)+(q-1))+1
    omega
  rw [hβ,twist_succ]
  by_cases ha : α%2=0 <;> by_cases hb : β%2=0 <;> simp [twist,ha,hb,hRaw]

#print axioms nativeKellerMixedPureBBTouch_signedAssoc21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
