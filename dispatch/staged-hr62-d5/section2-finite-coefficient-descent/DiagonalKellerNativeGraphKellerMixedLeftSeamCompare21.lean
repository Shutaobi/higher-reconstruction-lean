import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamCompare21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftSeamFaces21

/-! Read the real A/P_F seam after separating the literal last
A letter. Its old collapse evaluates the same shortened A shape,
keeps the original B suffix, and changes the middle to degree p+m
at that same cut; no re-expansion of the unary or merge rosters. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedSignedLeftSeam_match21 {a₀ a₁ a₂ : S} {b₀ b : T} {p m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a₁ a₂) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (a : (L.hom a₀ a₁).X p)
    (z : (M.hom b (F.obj a₀)).X m) (y : nativeHochTuple31 M u) :
    let v₀ := nativeHochShapeAppend31 v (.cons (z:=a₁) p (.nil a₀))
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b,v₀,m,u⟩
    let J := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) v u p m
    let X := nativeHochPureTensor31 (L:=L) v x
    let X₀ := nativeHochPureTensor31 (L:=L) v₀
      (nativeHochTupleAppend31 v (.cons (z:=a₁) p (.nil a₀)) x (a,PUnit.unit))
    let Y := nativeHochPureTensor31 (L:=M) u y
    let A : NativeGraphKellerCellInput21 F I := X₀ ⊗ₜ[k] (z ⊗ₜ[k] Y)
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let vv := nativeHochFill31 L v x
    let uu := nativeHochFill31 M u y
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let h : (vv.map (left F)).deg+(p-1+(m-1+(uu.map (right F)).deg))+(q+1)+1=n := by
      dsimp only [vv,uu,n,I,v₀,nativeGraphKellerCellOutDegree21]
      rw [Walk.deg_map,Walk.deg_map,nativeHochFill_deg31,nativeHochFill_deg31,nativeHochShapeAppend_deg31]
      change nativeHochDeg31 v+(p-1+(m-1+nativeHochDeg31 u))+(q+1)+1 =
        ((nativeHochDeg31 v+(p-1+0))+(m+nativeHochDeg31 u))+(q+1)
      omega
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2);
    -twist q (nativeKellerInteriorFaceHom21 F q I J C A) =
      twist (nativeHochDeg31 v+(p-1))
        (-collapse g (vv.map (left F)) ((left F).push a₀ a₁ p a) z (uu.map (right F)) h) := by
  intro v₀ I J X X₀ Y A n vv uu g h C
  let c := nativeKellerMixedSeamTargetCap21 F J.target q (J.degree_match q) X Y C
  have hv : vv.deg=nativeHochDeg31 v := nativeHochFill_deg31 v x
  have cRead (z' : (M.hom b (F.obj a₁)).X (p+m)) :
      c z' = twist vv.deg
        (g (literalMixedGraphWalk21 F vv z' uu) (n:=n) (by
          rw [literalMixedGraphWalk_degree21]
          have h' := h
          rw [Walk.deg_map,Walk.deg_map] at h'
          omega)) := by
    have hW : (literalMixedGraphWalk21 F vv z' uu).deg+(q+1)=n := by
      rw [literalMixedGraphWalk_degree21]
      have h' := h
      rw [Walk.deg_map,Walk.deg_map] at h'
      omega
    calc
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₂)).X) (C b₀ a₂ J.target (X ⊗ₜ[k] (z' ⊗ₜ[k] Y)))
          (J.degree_match q) := nativeKellerMixedSeamTargetCap_read21 F J.target q (J.degree_match q) X Y C z'
      _ = twist (nativeHochDeg31 v) (g (literalMixedGraphWalk21 F vv z' uu) hW) :=
        nativeKellerMixedSignedRawCoeff_atDegree21 F R v u x z' y (J.degree_match q)
      _ = _ := congrArg (fun d => twist d (g (literalMixedGraphWalk21 F vv z' uu) hW)) hv.symm
  let s : (M.hom b (F.obj a₁)).X (p+m) :=
    twist (nativeHochDeg31 v) (-M.m (rfl : p+m=p+m) (F.push a₀ a₁ p a) z)
  let X₁ := nativeHochTensor31 L v
  let AP := (L.hom a₀ a₁).X p
  let PB := (M.hom b (F.obj a₀)).X m ⊗[k] nativeHochTensor31 M u
  let E := nativeHochLastTensorSplit21 L v a₀ p
  let E' := TensorProduct.assoc k X₁ AP PB
  have hSplit : E X₀=X ⊗ₜ[k] a := nativeHochLastTensorSplit_pure21 L v x a
  have hPair : TensorProduct.map E.toLinearMap (LinearMap.id : PB →ₗ[k] PB) A =
      (X ⊗ₜ[k] a) ⊗ₜ[k] (z ⊗ₜ[k] Y) := by
    change TensorProduct.map E.toLinearMap (LinearMap.id : PB →ₗ[k] PB)
      (X₀ ⊗ₜ[k] (z ⊗ₜ[k] Y)) = _
    rw [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun H : X₁ ⊗[k] AP => H ⊗ₜ[k] (z ⊗ₜ[k] Y)) hSplit
  have hJ : J.linear A=X ⊗ₜ[k] (s ⊗ₜ[k] Y) := by
    let H := nativeKellerMixedLeftTensorAction21 F (a₀:=a₀) v u p m
    calc
      _ = H (E' (TensorProduct.map E.toLinearMap (LinearMap.id : PB →ₗ[k] PB) A)) := rfl
      _ = H (E' ((X ⊗ₜ[k] a) ⊗ₜ[k] (z ⊗ₜ[k] Y))) :=
        congrArg (fun Z : (X₁ ⊗[k] AP) ⊗[k] PB => H (E' Z)) hPair
      _ = H (X ⊗ₜ[k] (a ⊗ₜ[k] (z ⊗ₜ[k] Y))) := congrArg H (TensorProduct.assoc_tmul X a (z ⊗ₜ[k] Y))
      _ = _ := nativeKellerMixedLeftTensorAction_tmul21 F v u X a z Y
  have hFace : nativeKellerInteriorFaceHom21 F q I J C A = c s := by
    calc
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₂)).X) (C b₀ a₂ J.target (J.linear A))
          (J.degree_match q) := nativeKellerInteriorFaceHom_read21 F q I J C A
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₂)).X) (C b₀ a₂ J.target (X ⊗ₜ[k] (s ⊗ₜ[k] Y)))
          (J.degree_match q) := congrArg (fun H => Eq.ndrec (motive:=(M.hom b₀ (F.obj a₂)).X)
            (C b₀ a₂ J.target H) (J.degree_match q)) hJ
      _ = _ := (nativeKellerMixedSeamTargetCap_read21 F J.target q (J.degree_match q) X Y C s).symm
  have hTerm : nativeKellerMixedLeftHomTerm21 F (nativeHochDeg31 v) q c a z = -twist q (c s) :=
    congrArg (fun t : (M.hom b (F.obj a₁)).X (p+m) => -twist q (c (twist (nativeHochDeg31 v) t)))
      (nativeKellerMixedLeftAction_tmul21 F a z)
  have hOld := literalMixedGraphKellerLeftCollapse21 F g vv a z uu h c cRead
  rw [hv] at hOld
  exact (congrArg (fun Z : (M.hom b₀ (F.obj a₂)).X n => -twist q Z) hFace).trans
    (hTerm.symm.trans hOld.symm)

#print axioms nativeKellerMixedSignedLeftSeam_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
