import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! Coefficient Leibniz at the original A exterior/head overlap.
The two exterior-unary paths and the original suspended A-head
unary have exactly these signs after the same degree transport. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem leftHeadBoundary_twistLeibniz21 {V : Type*} [AddCommGroup V]
    (j : ℤ) (z x y : V) (h : z=x+twist j y) :
    twist j z+twist (j+1) x+ -y=0 := by
  have ht : twist j (x+twist j y)=twist j x+y := by
    by_cases hj : j%2=0
    · simp only [twist,if_pos hj]
    · simp only [twist,if_neg hj,neg_add_rev,neg_neg]
      exact add_comm _ _
  calc
    _ = (twist j x+y)+ -(twist j x)+ -y := by
      rw [h,ht,twist_succ]
    _ = ((twist j x+ -(twist j x))+y)+ -y := by
      exact congrArg (fun q => q+ -y)
        ((add_assoc _ _ _).trans
          ((congrArg (fun q => twist j x+q) (add_comm y (-(twist j x)))).trans (add_assoc _ _ _).symm))
    _ = _ := by rw [add_neg_cancel,zero_add,add_neg_cancel]

include F in
theorem nativeKellerMixedBarExteriorLeftHeadLeibniz_values21 {a₁ a₂ : S} (j p : ℤ)
    (o : (L.hom a₂ a).X j) (g : (L.hom a₁ a₂).X p)
    (e₀ : (j+1)+p=(j+p)+1) (e₁ : j+(p+1)=(j+p)+1) :
    let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o g
    let u := L.m (a:=a₁) (b:=a₂) (c:=a) e₀ ((L.hom a₂ a).d j o) g
    let v := L.m (a:=a₁) (b:=a₂) (c:=a) e₁ o ((L.hom a₁ a₂).d p g)
    twist j ((L.hom a₁ a).d (j+p) μ)+twist (j+1) u+ -v=0 := by
  intro μ u v
  have h : (L.hom a₁ a).d (j+p) μ=u+twist j v :=
    Table.Graph.differential F (A:=Sum.inl a₁) (B:=Sum.inl a₂) (C:=Sum.inl a)
      (rfl : j+p=j+p) o g
  exact leftHeadBoundary_twistLeibniz21 j _ u v h

def nativeKellerMixedBarExteriorTotalLeftAt21 {b₀ : T} {a₁ : S}
    (n : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ)
    (x : NativeGraphKellerCellInput21 F I) (e : (M.hom b b₀).X r) :
    (L.hom a₁ a).X j →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
  (nativeKellerMixedBarExteriorTotalRead21 F a b n I j r).comp
    ((TensorProduct.mk k ((L.hom a₁ a).X j)
      (NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r)).flip (x ⊗ₜ[k] e))

theorem nativeKellerMixedBarExteriorTotalLeftAt_cast21 {b₀ : T} {a₁ : S}
    (n : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁) {j j' : ℤ} (r : ℤ)
    (h : j=j') (x : NativeGraphKellerCellInput21 F I) (e : (M.hom b b₀).X r)
    (o : (L.hom a₁ a).X j) :
    nativeKellerMixedBarExteriorTotalLeftAt21 F a b n I j r x e o =
      nativeKellerMixedBarExteriorTotalLeftAt21 F a b n I j' r x e
        (cast (congrArg (fun p : ℤ => (L.hom a₁ a).X p) h) o) := by
  cases h
  rfl

theorem nativeKellerMixedBarExteriorLeftTwistProduct_cast21 {a₁ a₂ : S} {j p q : ℤ}
    (h : j+p=q) (d : ℤ) (o : (L.hom a₂ a).X j) (g : (L.hom a₁ a₂).X p) :
    cast (congrArg (fun q : ℤ => (L.hom a₁ a).X q) h)
      (twist d (L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o g)) =
      twist d (L.m (a:=a₁) (b:=a₂) (c:=a) h o g) := by
  cases h
  rfl

theorem nativeKellerMixedBarExteriorLeftNegProduct_cast21 {a₁ a₂ : S} {j p q : ℤ}
    (h : j+p=q) (o : (L.hom a₂ a).X j) (g : (L.hom a₁ a₂).X p) :
    cast (congrArg (fun q : ℤ => (L.hom a₁ a).X q) h)
      (-(L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o g)) =
      -(L.m (a:=a₁) (b:=a₂) (c:=a) h o g) := by
  cases h
  rfl

#print axioms nativeKellerMixedBarExteriorLeftHeadLeibniz_values21
#print axioms nativeKellerMixedBarExteriorTotalLeftAt_cast21
#print axioms nativeKellerMixedBarExteriorLeftTwistProduct_cast21
#print axioms nativeKellerMixedBarExteriorLeftNegProduct_cast21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
