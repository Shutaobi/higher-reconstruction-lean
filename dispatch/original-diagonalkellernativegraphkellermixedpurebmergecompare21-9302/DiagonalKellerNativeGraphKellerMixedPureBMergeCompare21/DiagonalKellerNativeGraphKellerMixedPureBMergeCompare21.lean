import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedPureAMergeCompare21

/-! Match the actual B-side pure merge, at any original B prefix
and tail, with the old collapse after the same one P_F arrow.
The signed prefix includes unsuspended |P_F| on the Keller side
and the old suspended |P_F|-1 on the Walk side. Both maps act on
the exact homogeneous output row, after the common degree casts. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedSignedPureBMerge_match21
    {a a₁ : S} {b b₀ b₁ b₂ b₃ : T} {p j m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (w : NativeHochShape31 T b₂ b₃) (u : NativeHochShape31 T b b₀)
    (x : nativeHochTuple31 L v) (z : (M.hom b₃ (F.obj a)).X m) (y : nativeHochTuple31 M w)
    (bL : (M.hom b₁ b₂).X p) (bR : (M.hom b₀ b₁).X j) (t : nativeHochTuple31 M u) :
    let w₀ := nativeHochShapeAppend31 w (.cons (z:=b₂) p (.cons (z:=b₁) j u))
    let I : NativeGraphKellerIndex21 b a₁ := ⟨a,b₃,v,m,w₀⟩
    let P := nativeKellerSidePairAfter21 (a₁:=b₁) w u p j
    let d := nativeHochDeg31 v+m
    let A := nativeKellerSidePairFace21 M P d
    let J := nativeKellerMixedInternalFaceFromB21 F I A
    let X := nativeHochPureTensor31 (L:=L) v x
    let Y := nativeHochPureTensor31 (L:=M) w₀
      (nativeHochTupleAppend31 (L:=M) w (.cons (z:=b₂) p (.cons (z:=b₁) j u)) y (bL,(bR,t)))
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let vv := nativeHochFill31 L v x
    let ww := nativeHochFill31 M w y
    let uu := nativeHochFill31 M u t
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let e : (literalMixedGraphWalk21 F vv z ww).deg+(p-1+(j-1+(uu.map (right F)).deg))+(q+1)+1=n := by
      dsimp only [vv,ww,uu,n,I,w₀,nativeGraphKellerCellOutDegree21]
      simp only [Walk.deg_map,literalMixedGraphWalk_degree21,nativeHochFill_deg31,nativeHochShapeAppend_deg31]
      change (nativeHochDeg31 v+(m-1+nativeHochDeg31 w))+(p-1+(j-1+nativeHochDeg31 u))+(q+1)+1 =
        (nativeHochDeg31 v+(m+(nativeHochDeg31 w+(p-1+(j-1+nativeHochDeg31 u)))))+(q+1)
      omega
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2);
    -twist q (nativeKellerInteriorFaceHom21 F q I J C (X ⊗ₜ[k] (z ⊗ₜ[k] Y))) =
      twist (nativeHochDeg31 v) (-collapse g (literalMixedGraphWalk21 F vv z ww)
        ((right F).push b₁ b₂ p bL) ((right F).push b₀ b₁ j bR) (uu.map (right F)) e) := by
  intro w₀ I P d A J X Y n vv ww uu g e C
  let w₁ := nativeHochShapeAppend31 w (.cons (z:=b₂) (p+j) u)
  let I' : NativeGraphKellerIndex21 b a₁ := ⟨a,b₃,v,m,w₁⟩
  let V := (M.hom b (F.obj a₁)).X n
  have h₁ : nativeGraphKellerCellOutDegree21 I' q=n := by
    change (nativeHochDeg31 v+(m+nativeHochDeg31 w₁))+q =
      (nativeHochDeg31 v+(m+nativeHochDeg31 w₀))+(q+1)
    have hh : nativeHochDeg31 w₁=nativeHochDeg31 w₀+1 := nativeKellerBarInternalMerge_degree21 w u p j
    omega
  let pack : nativeHochTensor31 M w₁ →ₗ[k] NativeGraphKellerCellInput21 F I' :=
    (TensorProduct.mk k (nativeHochTensor31 L v)
      ((M.hom b₃ (F.obj a)).X m ⊗[k] nativeHochTensor31 M w₁) X).comp
      (TensorProduct.mk k ((M.hom b₃ (F.obj a)).X m) (nativeHochTensor31 M w₁) z)
  let cap : (M.hom b₀ b₂).X (p+j) →ₗ[k] V :=
    (rawDiffTransportLM31 (M.hom b (F.obj a₁)) h₁).comp
      ((C b a₁ I').comp (pack.comp (nativeKellerMergeVariableSlot21 M w u y t (p+j))))
  let tuple₁ (s : (M.hom b₀ b₂).X (p+j)) : nativeHochTuple31 M w₁ :=
    nativeHochTupleAppend31 (L:=M) w (.cons (z:=b₂) (p+j) u) y (s,t)
  have cap_apply (s : (M.hom b₀ b₂).X (p+j)) :
      cap s = Eq.ndrec (motive:=(M.hom b (F.obj a₁)).X)
        (C b a₁ I' (X ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) w₁ (tuple₁ s)))) h₁ := by
    change rawDiffTransportLM31 (M.hom b (F.obj a₁)) h₁
      (C b a₁ I' (X ⊗ₜ[k] (z ⊗ₜ[k] nativeKellerMergeVariableSlot21 M w u y t (p+j) s))) = _
    exact (congrArg (fun H : nativeHochTensor31 M w₁ =>
      rawDiffTransportLM31 (M.hom b (F.obj a₁)) h₁ (C b a₁ I' (X ⊗ₜ[k] (z ⊗ₜ[k] H))))
      (nativeKellerMergeVariableSlot_pure21 M w u y t s)).trans (rawDiffTransportLM31_apply _ _ _)
  have cRead (s : (M.hom b₀ b₂).X (p+j)) :
      cap s = twist vv.deg
        (g (literalMixedGraphWalk21 F vv z (ww.append (Walk.cons s uu)))
          (n:=n) (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
                     have e' := e
                     rw [Walk.deg_map,literalMixedGraphWalk_degree21] at e'
                     omega)) := by
    let W := nativeHochFill31 M w₁ (tuple₁ s)
    have hW : W=ww.append (Walk.cons s uu) :=
      nativeHochFillAppend31 (L:=M) w (.cons (z:=b₂) (p+j) u) y (s,t)
    calc
      _ = _ := cap_apply s
      _ = twist (nativeHochDeg31 v) (g (literalMixedGraphWalk21 F vv z W) (n:=n) (by
          rw [hW,literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
          have e' := e
          rw [Walk.deg_map,literalMixedGraphWalk_degree21] at e'
          omega)) := nativeKellerMixedSignedRawCoeff_atDegree21 F R v w₁ x z (tuple₁ s) h₁
      _ = _ := by
        let U := literalMixedGraphWalk21 F vv z (ww.append (Walk.cons s uu))
        have hU : U.deg+(q+1)=n := by
          dsimp only [U]
          rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
          have e' := e
          rw [Walk.deg_map,literalMixedGraphWalk_degree21] at e'
          omega
        let c : V := g U (n:=n) hU
        calc
          _ = twist (nativeHochDeg31 v) c :=
            congrArg (twist (nativeHochDeg31 v))
              (term_congr g (congrArg (literalMixedGraphWalk21 F vv z) hW))
          _ = _ := congrArg (fun j : ℤ => twist j c) (nativeHochFill_deg31 v x).symm
  let read : (Σ U : NativeHochShape31 T b b₃, (nativeHochTensor31 M U : Type (max u v))) → V :=
    fun U =>
      let K : NativeGraphKellerIndex21 b a₁ := ⟨a,b₃,v,m,U.1⟩
      if e : nativeGraphKellerCellOutDegree21 K q=n then
        Eq.ndrec (motive:=(M.hom b (F.obj a₁)).X) (C b a₁ K (X ⊗ₜ[k] (z ⊗ₜ[k] U.2))) e else 0
  have read_apply (U : NativeHochShape31 T b b₃) (H : nativeHochTensor31 M U)
      (e : nativeGraphKellerCellOutDegree21 (⟨a,b₃,v,m,U⟩ : NativeGraphKellerIndex21 b a₁) q=n) :
      read ⟨U,H⟩ = Eq.ndrec (motive:=(M.hom b (F.obj a₁)).X)
        (C b a₁ ⟨a,b₃,v,m,U⟩ (X ⊗ₜ[k] (z ⊗ₜ[k] H))) e :=
    dif_pos e
  let s := twist (d+nativeHochDeg31 w+(p-1)) (M.m (rfl : p+j=p+j) bL bR)
  have hpair : read ⟨A.target,A.linear Y⟩ =
      read ⟨w₁,nativeHochPureTensor31 (L:=M) w₁ (tuple₁ s)⟩ :=
    congrArg read (nativeKellerSidePairAfter_tensor21 M w u bL bR y t d)
  have hJ : J.linear (X ⊗ₜ[k] (z ⊗ₜ[k] Y)) = X ⊗ₜ[k] (z ⊗ₜ[k] A.linear Y) := by
    change TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id A.linear)
      (X ⊗ₜ[k] (z ⊗ₜ[k] Y)) = _
    simp only [TensorProduct.map_tmul,LinearMap.id_apply]
  have hFace : nativeKellerInteriorFaceHom21 F q I J C (X ⊗ₜ[k] (z ⊗ₜ[k] Y)) = cap s := by
    calc
      _ = Eq.ndrec (motive:=(M.hom b (F.obj a₁)).X) (C b a₁ J.target (J.linear (X ⊗ₜ[k] (z ⊗ₜ[k] Y))))
          (J.degree_match q) := nativeKellerInteriorFaceHom_read21 F q I J C (X ⊗ₜ[k] (z ⊗ₜ[k] Y))
      _ = Eq.ndrec (motive:=(M.hom b (F.obj a₁)).X) (C b a₁ J.target (X ⊗ₜ[k] (z ⊗ₜ[k] A.linear Y)))
          (J.degree_match q) := congrArg (fun W' => Eq.ndrec
            (motive:=(M.hom b (F.obj a₁)).X) (C b a₁ J.target W') (J.degree_match q)) hJ
      _ = read ⟨A.target,A.linear Y⟩ := (read_apply A.target (A.linear Y) (J.degree_match q)).symm
      _ = _ := hpair
      _ = _ := (read_apply w₁ (nativeHochPureTensor31 (L:=M) w₁ (tuple₁ s)) h₁).trans (cap_apply s).symm
  have hOld := literalMixedGraphKellerSuffixInternalCollapse21 F g vv z ww bL bR uu e cap cRead
  have hSlot : nativeKellerBarSlotMerge21 M (vv.deg+m+ww.deg) p j (bL ⊗ₜ[k] bR) = s := by
    change nativeKellerBarSlotMerge21 M (vv.deg+m+ww.deg) p j (bL ⊗ₜ[k] bR) =
      twist ((nativeHochDeg31 v+m)+nativeHochDeg31 w+(p-1)) (M.m (rfl : p+j=p+j) bL bR)
    rw [nativeKellerBarSlotMerge_tmul21,show vv.deg=nativeHochDeg31 v from nativeHochFill_deg31 v x,
      show ww.deg=nativeHochDeg31 w from nativeHochFill_deg31 w y]
  rw [hSlot,show vv.deg=nativeHochDeg31 v from nativeHochFill_deg31 v x] at hOld
  exact (congrArg (fun H : V => -twist q H) hFace).trans hOld.symm

#print axioms nativeKellerMixedSignedPureBMerge_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
