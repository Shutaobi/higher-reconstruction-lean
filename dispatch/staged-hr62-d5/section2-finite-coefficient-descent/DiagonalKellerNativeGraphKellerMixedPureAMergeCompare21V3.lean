import HigherReconstruction.DiagonalKellerNativeHochBarSidePairAfterRead21V2
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedAtDegree21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedInternalCollapse21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedFaceSum21
import HigherReconstruction.DiagonalWalkRawDiff31

/-! Match the actual A-side pure merge at any original prefix and
tail with the original signed collapse of the same mixed Walk.
The coefficient used in the old collapse lemma is the restriction
of the actual signed mixed Hom row, not a separately supplied C. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMergeVariableSlot21 (N : Table.{u,max u v,w} k S)
    {c a₀ a₂ a₃ : S} (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀)
    (x : nativeHochTuple31 N v) (y : nativeHochTuple31 N w) (s : ℤ) :
    (N.hom a₀ a₂).X s →ₗ[k] nativeHochTensor31 N (nativeHochShapeAppend31 v (.cons (z:=a₂) s w)) :=
  let U := (N.hom a₀ a₂).X s
  let Y := nativeHochTensor31 N w
  let X := nativeHochTensor31 N v
  (nativeHochAppendTensorEquiv21 (L:=N) v (.cons (z:=a₂) s w)).toLinearMap.comp
    ((TensorProduct.mk k X (U ⊗[k] Y) (nativeHochPureTensor31 (L:=N) v x)).comp
      ((TensorProduct.mk k U Y).flip (nativeHochPureTensor31 (L:=N) w y)))

theorem nativeKellerMergeVariableSlot_pure21 (N : Table.{u,max u v,w} k S)
    {c a₀ a₂ a₃ : S} (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀)
    (x : nativeHochTuple31 N v) (y : nativeHochTuple31 N w) {s : ℤ} (a : (N.hom a₀ a₂).X s) :
    nativeKellerMergeVariableSlot21 N v w x y s a =
      nativeHochPureTensor31 (L:=N) (nativeHochShapeAppend31 v (.cons (z:=a₂) s w))
        (nativeHochTupleAppend31 (L:=N) v (.cons (z:=a₂) s w) x (a,y)) :=
  nativeHochAppendTensorEquiv_pure21 (L:=N) v (.cons (z:=a₂) s w) x (a,y)

theorem nativeKellerMixedSignedPureAMerge_match21
    {c a₀ a₁ a₂ a₃ : S} {b₀ b : T} {p j m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (a : (L.hom a₁ a₂).X p) (a' : (L.hom a₀ a₁).X j)
    (y : nativeHochTuple31 L w) (z : (M.hom b (F.obj c)).X m) (t : nativeHochTuple31 M u) :
    let v₀ := nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w))
    let I : NativeGraphKellerIndex21 b₀ a₃ := ⟨c,b,v₀,m,u⟩
    let P := nativeKellerSidePairAfter21 (a₁:=a₁) v w p j
    let A := nativeKellerSidePairFace21 L P 0
    let J := nativeKellerMixedInternalFaceFromA21 F I A
    let X := nativeHochPureTensor31 (L:=L) v₀
      (nativeHochTupleAppend31 (L:=L) v (.cons (z:=a₂) p (.cons (z:=a₁) j w)) x (a,(a',y)))
    let Y := z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u t
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let vv := nativeHochFill31 L v x
    let ww := nativeHochFill31 L w y
    let uu := nativeHochFill31 M u t
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let e : (vv.map (left F)).deg+(p-1+(j-1+(literalMixedGraphWalk21 F ww z uu).deg))+(q+1)+1=n := by
      dsimp only [vv,ww,uu,n,I,v₀,nativeGraphKellerCellOutDegree21]
      simp only [Walk.deg_map,literalMixedGraphWalk_degree21,nativeHochFill_deg31,nativeHochShapeAppend_deg31]
      change nativeHochDeg31 v+(p-1+(j-1+(nativeHochDeg31 w+(m-1+nativeHochDeg31 u))))+(q+1)+1 =
        ((nativeHochDeg31 v+(p-1+(j-1+nativeHochDeg31 w)))+(m+nativeHochDeg31 u))+(q+1)
      omega
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2);
    -twist q (nativeKellerInteriorFaceHom21 F q I J C (X ⊗ₜ[k] Y)) =
      twist (nativeHochDeg31 v₀) (-collapse g (vv.map (left F))
        ((left F).push a₁ a₂ p a) ((left F).push a₀ a₁ j a') (literalMixedGraphWalk21 F ww z uu) e) := by
  intro v₀ I P A J X Y n vv ww uu g e C
  let v₁ := nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) w)
  let I' : NativeGraphKellerIndex21 b₀ a₃ := ⟨c,b,v₁,m,u⟩
  let V := (M.hom b₀ (F.obj a₃)).X n
  have h₁ : nativeGraphKellerCellOutDegree21 I' q=n := by
    change (nativeHochDeg31 v₁+(m+nativeHochDeg31 u))+q =
      (nativeHochDeg31 v₀+(m+nativeHochDeg31 u))+(q+1)
    have hh : nativeHochDeg31 v₁=nativeHochDeg31 v₀+1 := nativeKellerBarInternalMerge_degree21 v w p j
    omega
  let pack : nativeHochTensor31 L v₁ →ₗ[k] NativeGraphKellerCellInput21 F I' :=
    (TensorProduct.mk k (nativeHochTensor31 L v₁)
      ((M.hom b (F.obj c)).X m ⊗[k] nativeHochTensor31 M u)).flip Y
  let cap : (L.hom a₀ a₂).X (p+j) →ₗ[k] V :=
    (rawDiffTransportLM31 (M.hom b₀ (F.obj a₃)) h₁).comp
      ((C b₀ a₃ I').comp (pack.comp (nativeKellerMergeVariableSlot21 L v w x y (p+j))))
  let tuple₁ (s : (L.hom a₀ a₂).X (p+j)) : nativeHochTuple31 L v₁ :=
    nativeHochTupleAppend31 (L:=L) v (.cons (z:=a₂) (p+j) w) x (s,y)
  have cap_apply (s : (L.hom a₀ a₂).X (p+j)) :
      cap s = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₃)).X)
        (C b₀ a₃ I' (nativeHochPureTensor31 (L:=L) v₁ (tuple₁ s) ⊗ₜ[k] Y)) h₁ := by
    change rawDiffTransportLM31 (M.hom b₀ (F.obj a₃)) h₁
      (C b₀ a₃ I' (nativeKellerMergeVariableSlot21 L v w x y (p+j) s ⊗ₜ[k] Y)) = _
    exact (congrArg (fun H : nativeHochTensor31 L v₁ =>
      rawDiffTransportLM31 (M.hom b₀ (F.obj a₃)) h₁ (C b₀ a₃ I' (H ⊗ₜ[k] Y)))
      (nativeKellerMergeVariableSlot_pure21 L v w x y s)).trans (rawDiffTransportLM31_apply _ _ _)
  have cRead (s : (L.hom a₀ a₂).X (p+j)) :
      cap s = twist (vv.deg+(p+j-1+ww.deg))
        (g (literalMixedGraphWalk21 F (vv.append (Walk.cons s ww)) z uu)
          (n:=n) (by rw [literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
                     have e' := e
                     rw [Walk.deg_map,literalMixedGraphWalk_degree21] at e'
                     omega)) := by
    let W := nativeHochFill31 L v₁ (tuple₁ s)
    have hW : W=vv.append (Walk.cons s ww) :=
      nativeHochFillAppend31 (L:=L) v (.cons (z:=a₂) (p+j) w) x (s,y)
    have hphase : nativeHochDeg31 v₁=vv.deg+(p+j-1+ww.deg) := by
      calc
        _ = nativeHochDeg31 v+(p+j-1+nativeHochDeg31 w) :=
          nativeHochShapeAppend_deg31 v (.cons (z:=a₂) (p+j) w)
        _ = _ := by rw [show vv.deg=nativeHochDeg31 v from nativeHochFill_deg31 v x,
          show ww.deg=nativeHochDeg31 w from nativeHochFill_deg31 w y]
    calc
      _ = _ := cap_apply s
      _ = twist (nativeHochDeg31 v₁) (g (literalMixedGraphWalk21 F W z uu) (n:=n) (by
          rw [hW,literalMixedGraphWalk_degree21,Walk.deg_append,Walk.deg_cons]
          have e' := e
          rw [Walk.deg_map,literalMixedGraphWalk_degree21] at e'
          omega)) := nativeKellerMixedSignedRawCoeff_atDegree21 F R v₁ u (tuple₁ s) z t h₁
      _ = _ := by
        rw [hphase]
        exact congrArg (twist (vv.deg+(p+j-1+ww.deg)))
          (term_congr g (congrArg (fun W' => literalMixedGraphWalk21 F W' z uu) hW))
  let read : (Σ U : NativeHochShape31 S c a₃, (nativeHochTensor31 L U : Type (max u v))) → V :=
    fun U =>
      let K : NativeGraphKellerIndex21 b₀ a₃ := ⟨c,b,U.1,m,u⟩
      if e : nativeGraphKellerCellOutDegree21 K q=n then
        Eq.ndrec (motive:=(M.hom b₀ (F.obj a₃)).X) (C b₀ a₃ K (U.2 ⊗ₜ[k] Y)) e else 0
  have read_apply (U : NativeHochShape31 S c a₃) (H : nativeHochTensor31 L U)
      (e : nativeGraphKellerCellOutDegree21 (⟨c,b,U,m,u⟩ : NativeGraphKellerIndex21 b₀ a₃) q=n) :
      read ⟨U,H⟩ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₃)).X)
        (C b₀ a₃ ⟨c,b,U,m,u⟩ (H ⊗ₜ[k] Y)) e :=
    dif_pos e
  let s := twist (0+nativeHochDeg31 v+(p-1)) (L.m (rfl : p+j=p+j) a a')
  have hpair : read ⟨A.target,A.linear X⟩ =
      read ⟨v₁,nativeHochPureTensor31 (L:=L) v₁ (tuple₁ s)⟩ :=
    congrArg read (nativeKellerSidePairAfter_tensor21 L v w a a' x y 0)
  have hJ : J.linear (X ⊗ₜ[k] Y) = A.linear X ⊗ₜ[k] Y := by
    change TensorProduct.map A.linear LinearMap.id (X ⊗ₜ[k] Y) = _
    rw [TensorProduct.map_tmul,LinearMap.id_apply]
  have hFace : nativeKellerInteriorFaceHom21 F q I J C (X ⊗ₜ[k] Y) = cap s := by
    calc
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₃)).X) (C b₀ a₃ J.target (J.linear (X ⊗ₜ[k] Y)))
          (J.degree_match q) := nativeKellerInteriorFaceHom_read21 F q I J C (X ⊗ₜ[k] Y)
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₃)).X) (C b₀ a₃ J.target (A.linear X ⊗ₜ[k] Y))
          (J.degree_match q) := congrArg (fun W' => Eq.ndrec
            (motive:=(M.hom b₀ (F.obj a₃)).X) (C b₀ a₃ J.target W') (J.degree_match q)) hJ
      _ = read ⟨A.target,A.linear X⟩ := (read_apply A.target (A.linear X) (J.degree_match q)).symm
      _ = _ := hpair
      _ = _ := (read_apply v₁ (nativeHochPureTensor31 (L:=L) v₁ (tuple₁ s)) h₁).trans (cap_apply s).symm
  have hOld := literalMixedGraphKellerPrefixInternalCollapse21 F g vv a a' ww z uu e cap cRead
  have hSlot : nativeKellerBarSlotMerge21 L vv.deg p j (a ⊗ₜ[k] a') = s := by
    change nativeKellerBarSlotMerge21 L vv.deg p j (a ⊗ₜ[k] a') =
      twist (0+nativeHochDeg31 v+(p-1)) (L.m (rfl : p+j=p+j) a a')
    rw [nativeKellerBarSlotMerge_tmul21,zero_add,
      show vv.deg=nativeHochDeg31 v from nativeHochFill_deg31 v x]
  have hPhase : (vv.append (Walk.cons a (Walk.cons a' ww))).deg=nativeHochDeg31 v₀ := by
    calc
      _ = vv.deg+(p-1+(j-1+ww.deg)) := by rw [Walk.deg_append,Walk.deg_cons,Walk.deg_cons]
      _ = nativeHochDeg31 v+(p-1+(j-1+nativeHochDeg31 w)) := by
        rw [show vv.deg=nativeHochDeg31 v from nativeHochFill_deg31 v x,
          show ww.deg=nativeHochDeg31 w from nativeHochFill_deg31 w y]
      _ = _ := (nativeHochShapeAppend_deg31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w))).symm
  rw [hSlot,hPhase] at hOld
  exact (congrArg (fun H : V => -twist q H) hFace).trans hOld.symm

#print axioms nativeKellerMixedSignedPureAMerge_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
