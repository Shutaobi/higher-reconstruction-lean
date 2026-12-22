import HigherReconstruction.DiagonalKellerNativeGraphMixedArity21

/-! Consuming an actual neighbor at either mixed seam lowers the
original graph arity by one and raises the actual homogeneous shape
degree by one. Both native shapes keep the same outside endpoints. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

private theorem nativeKellerSeam_appendSingleton_length21 {a₀ a₁ a₂ : S}
    (v : NativeHochShape31 S a₁ a₂) (p : ℤ) :
    nativeHochLength31 (nativeHochShapeAppend31 v (.cons p (.nil a₀))) = nativeHochLength31 v+1 := by
  induction v with
  | nil => rfl
  | cons q v ih =>
    change nativeHochLength31 (nativeHochShapeAppend31 v (.cons p (.nil a₀)))+1=_
    rw [ih]
    rfl

theorem nativeKellerMixedLeftSeam_size21 {a₀ a₁ a₂ : S} {b₀ b : T}
    (v : NativeHochShape31 S a₁ a₂) (u : NativeHochShape31 T b₀ b) (p m : ℤ) :
    let old := nativeGraphMixedShape21 F (nativeHochShapeAppend31 v (.cons p (.nil a₀))) m u
    let new := nativeGraphMixedShape21 F v (p+m) u
    nativeHochLength31 old = nativeHochLength31 new+1 ∧
      nativeHochDeg31 new = nativeHochDeg31 old+1 := by
  intro old new
  constructor
  · dsimp only [old,new]
    rw [nativeGraphMixedShape_length21,nativeGraphMixedShape_length21,nativeKellerSeam_appendSingleton_length21]
    omega
  · dsimp only [old,new]
    rw [nativeGraphMixedShape_degree21,nativeGraphMixedShape_degree21,nativeHochShapeAppend_deg31]
    change nativeHochDeg31 v+(p+m-1+nativeHochDeg31 u) =
      (nativeHochDeg31 v+(p-1+0)+(m-1+nativeHochDeg31 u))+1
    omega

theorem nativeKellerMixedRightSeam_size21 {a a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b₁) (m p : ℤ) :
    let old := nativeGraphMixedShape21 F v m (.cons (z:=b₂) p u)
    let new := nativeGraphMixedShape21 F v (m+p) u
    nativeHochLength31 old = nativeHochLength31 new+1 ∧
      nativeHochDeg31 new = nativeHochDeg31 old+1 := by
  intro old new
  constructor
  · dsimp only [old,new]
    rw [nativeGraphMixedShape_length21,nativeGraphMixedShape_length21]
    change nativeHochLength31 v+(nativeHochLength31 u+1)+1 =
      (nativeHochLength31 v+nativeHochLength31 u+1)+1
    omega
  · dsimp only [old,new]
    rw [nativeGraphMixedShape_degree21,nativeGraphMixedShape_degree21]
    change nativeHochDeg31 v+(m+p-1+nativeHochDeg31 u) =
      (nativeHochDeg31 v+(m-1+(p-1+nativeHochDeg31 u)))+1
    omega

#print axioms nativeKellerMixedLeftSeam_size21
#print axioms nativeKellerMixedRightSeam_size21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
