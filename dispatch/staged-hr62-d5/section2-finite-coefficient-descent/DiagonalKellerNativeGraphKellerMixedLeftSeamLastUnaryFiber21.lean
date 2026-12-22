import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftSeamFaces21
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryLast21

/-! Native input fiber for the last-A incident Leibniz triple.
The same appended final A arrow is used by the native A/P seam
and by the last entry of the actual A unary list. The latter
read retains the entire dependent A label, rather than identifying
two different target tensor types by type-class search. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedInternalLeftSeam_pure21 {a₀ a₁ a₂ : S} {b₀ b₁ : T} {p m : ℤ}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁)
    (x : nativeHochTuple31 L vA) (g : (L.hom a₀ a₁).X p)
    (z : (M.hom b₁ (F.obj a₀)).X m) (y : nativeHochTensor31 M vB) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let X₀ := nativeHochPureTensor31 (L:=L) W
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) p (.nil a₀)) x (g,PUnit.unit))
    let X := nativeHochPureTensor31 (L:=L) vA x
    let z' := -M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁)
      (rfl : p+m=p+m) (F.push a₀ a₁ p g) z
    (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m).linear
        (X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      X ⊗ₜ[k] (twist (nativeHochDeg31 vA) z' ⊗ₜ[k] y) := by
  intro W X₀ X z'
  let A := nativeHochTensor31 L vA
  let P := (L.hom a₀ a₁).X p
  let B := (M.hom b₁ (F.obj a₀)).X m ⊗[k] nativeHochTensor31 M vB
  let E := nativeHochLastTensorSplit21 L vA a₀ p
  let E' := TensorProduct.assoc k A P B
  let eB : B →ₗ[k] B := LinearMap.id
  let H := nativeKellerMixedLeftTensorAction21 F (a₀:=a₀) vA vB p m
  have hE : E X₀=X ⊗ₜ[k] g := nativeHochLastTensorSplit_pure21 L vA x g
  have hA : (TensorProduct.map E.toLinearMap eB) (X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      (X ⊗ₜ[k] g) ⊗ₜ[k] (z ⊗ₜ[k] y) :=
    (TensorProduct.map_tmul E.toLinearMap eB X₀ (z ⊗ₜ[k] y)).trans
      (congrArg (fun T₀ : A ⊗[k] P => T₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) hE)
  calc
    _ = H (E' ((TensorProduct.map E.toLinearMap eB) (X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)))) := rfl
    _ = H (E' ((X ⊗ₜ[k] g) ⊗ₜ[k] (z ⊗ₜ[k] y))) := congrArg (fun t => H (E' t)) hA
    _ = H (X ⊗ₜ[k] (g ⊗ₜ[k] (z ⊗ₜ[k] y))) := congrArg H (TensorProduct.assoc_tmul X g (z ⊗ₜ[k] y))
    _ = _ := nativeKellerMixedLeftTensorAction_tmul21 F vA vB X g z y

theorem nativeKellerMixedInternalLastAUnary_fiber21 {a₀ a₁ a₂ : S} {b₀ b₁ : T} {p m : ℤ}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁)
    (x : nativeHochTuple31 L vA) (g : (L.hom a₀ a₁).X p)
    (z : (M.hom b₁ (F.obj a₀)).X m) (y : nativeHochTensor31 M vB) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let W' := nativeHochShapeAppend31 vA (.cons (z:=a₁) (p+1) (.nil a₀))
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,W,m,vB⟩
    let H := nativeKellerSideUnaryLast21 L vA a₀ p 0
    let U := nativeKellerMixedInternalFaceFromA21 F I H
    let X := nativeHochPureTensor31 (L:=L) W
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) p (.nil a₀)) x (g,PUnit.unit))
    let X' := nativeHochPureTensor31 (L:=L) W'
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) (p+1) (.nil a₀)) x
        (-twist (nativeHochDeg31 vA) ((L.hom a₀ a₁).d p g),PUnit.unit))
    (⟨H.target,U.linear (X ⊗ₜ[k] (z ⊗ₜ[k] y))⟩ :
      Σ s : NativeHochShape31 S a₀ a₂,
        NativeGraphKellerCellInput21 F (⟨a₀,b₁,s,m,vB⟩ : NativeGraphKellerIndex21 b₀ a₂)) =
    ⟨W',X' ⊗ₜ[k] (z ⊗ₜ[k] y)⟩ := by
  intro W W' I H U X X'
  let B := (M.hom b₁ (F.obj a₀)).X m ⊗[k] nativeHochTensor31 M vB
  let idB : B →ₗ[k] B := LinearMap.id
  let pack (s : Σ t : NativeHochShape31 S a₀ a₂, (nativeHochTensor31 L t : Type (max u v))) :
      Σ t : NativeHochShape31 S a₀ a₂,
        NativeGraphKellerCellInput21 F (⟨a₀,b₁,t,m,vB⟩ : NativeGraphKellerIndex21 b₀ a₂) :=
    ⟨s.1,s.2 ⊗ₜ[k] (z ⊗ₜ[k] y)⟩
  have h0 : U.linear (X ⊗ₜ[k] (z ⊗ₜ[k] y))=(H.linear X) ⊗ₜ[k] (z ⊗ₜ[k] y) :=
    TensorProduct.map_tmul H.linear idB X (z ⊗ₜ[k] y)
  have h1 : (⟨H.target,H.linear X⟩ :
      Σ s : NativeHochShape31 S a₀ a₂,(nativeHochTensor31 L s : Type (max u v))) = ⟨W',X'⟩ := by
    simpa only [zero_add] using nativeKellerSideUnaryLast_tensor21 L vA g x 0
  calc
    _ = pack ⟨H.target,H.linear X⟩ :=
      congrArg (fun q =>
        (⟨H.target,q⟩ : Σ s : NativeHochShape31 S a₀ a₂,
          NativeGraphKellerCellInput21 F (⟨a₀,b₁,s,m,vB⟩ : NativeGraphKellerIndex21 b₀ a₂))) h0
    _ = _ := congrArg pack h1

#print axioms nativeKellerMixedInternalLeftSeam_pure21
#print axioms nativeKellerMixedInternalLastAUnary_fiber21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
