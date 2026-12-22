import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSeamAction21

/-! Leibniz on the actual (B,B,A) corner of the original graph.
The incident paths at the first-B seam carry signs m, m+1,
and minus. Both multiplications are transferred to the literal
common Middle degree m+p+1, not compared to an unrelated action. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem rightSeamGraphLeibniz_sign21 {V : Type*} [AddCommGroup V]
    (m : ℤ) (z u v : V) (h : z=u+twist m v) :
    twist m z+twist (m+1) u+ -v=0 := by
  have ht : twist m (u+twist m v)=twist m u+v := by
    by_cases hm : m%2=0
    · simp only [twist,if_pos hm]
    · simp only [twist,if_neg hm,neg_add_rev,neg_neg]
      exact add_comm _ _
  calc
    _ = (twist m u+v)+ -(twist m u)+ -v := by rw [h,ht,twist_succ]
    _ = ((twist m u+ -(twist m u))+v)+ -v :=
      congrArg (fun q => q+ -v)
        ((add_assoc _ _ _).trans
          ((congrArg (fun q => twist m u+q) (add_comm v (-(twist m u)))).trans (add_assoc _ _ _).symm))
    _ = _ := by rw [add_neg_cancel,zero_add,add_neg_cancel]

theorem nativeKellerMixedRightSeam_graphLeibnizValues21 {c : S} {b₁ b₂ : T} (m p : ℤ)
    (z : (M.hom b₂ (F.obj c)).X m) (y : (M.hom b₁ b₂).X p)
    (eP : (m+1)+p=(m+p)+1) (eB : m+(p+1)=(m+p)+1) :
    let μ := M.m (a:=b₁) (b:=b₂) (c:=F.obj c) (rfl : m+p=m+p) z y
    let μP := M.m (a:=b₁) (b:=b₂) (c:=F.obj c) eP ((M.hom b₂ (F.obj c)).d m z) y
    let μB := M.m (a:=b₁) (b:=b₂) (c:=F.obj c) eB z ((M.hom b₁ b₂).d p y)
    twist m ((M.hom b₁ (F.obj c)).d (m+p) μ)+twist (m+1) μP+ -μB=0 := by
  intro μ μP μB
  have h : (M.hom b₁ (F.obj c)).d (m+p) μ=μP+twist m μB :=
    Table.Graph.differential F (A:=Sum.inr b₁) (B:=Sum.inr b₂) (C:=Sum.inl c)
      (rfl : m+p=m+p) z y
  exact rightSeamGraphLeibniz_sign21 m _ μP μB h

#print axioms nativeKellerMixedRightSeam_graphLeibnizValues21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
