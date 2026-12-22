import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSeamAction21

/-! The actual left (B,A,A) graph-action Leibniz coefficients.
The same F pushed last A letter and its same original P_F input
are retained. Neither target parenthesization changes the cut. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedLeftSeam_graphLeibnizValues21 {a₀ a₁ : S} {b₁ : T} (p m : ℤ)
    (g : (L.hom a₀ a₁).X p) (z : (M.hom b₁ (F.obj a₀)).X m)
    (eP : p+(m+1)=(p+m)+1) (eA : (p+1)+m=(p+m)+1) :
    let μ := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+m=p+m) (F.push a₀ a₁ p g) z
    let μP := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) eP
      (F.push a₀ a₁ p g) ((M.hom b₁ (F.obj a₀)).d m z)
    let μA := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) eA
      (F.push a₀ a₁ (p+1) ((L.hom a₀ a₁).d p g)) z;
    -((M.hom b₁ (F.obj a₁)).d (p+m) μ)+twist p μP+μA=0 := by
  intro μ μP μA
  have h : (M.hom b₁ (F.obj a₁)).d (p+m) μ=μA+twist p μP :=
    Table.Graph.differential F (A:=Sum.inr b₁) (B:=Sum.inl a₀) (C:=Sum.inl a₁)
      (rfl : p+m=p+m) g z
  calc
    _ = -(μA+twist p μP)+twist p μP+μA := congrArg (fun y => -y+twist p μP+μA) h
    _ = -(μA+twist p μP)+(twist p μP+μA) := add_assoc _ _ _
    _ = -(μA+twist p μP)+(μA+twist p μP) := congrArg (fun y => -(μA+twist p μP)+y) (add_comm _ _)
    _ = _ := neg_add_cancel _

#print axioms nativeKellerMixedLeftSeam_graphLeibnizValues21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
