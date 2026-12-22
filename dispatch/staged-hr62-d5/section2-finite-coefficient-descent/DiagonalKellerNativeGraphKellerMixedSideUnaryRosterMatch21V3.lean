import HigherReconstruction.DiagonalKellerLiteralWalkRawUnaryRows21
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaceReads21V2
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedAtDegree21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedInternalFaces21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphPureRightMerge21

/-! The actual signed unary roster in scan order. The dot at the
current side entry uses the original linear slot of the original
multilinear coefficient. The same unsigned middle convention is
encoded by the difference of prefix degrees: 0 before A and 1
after P_F before B. There is no rank/cut enumeration for unary. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {N : Table.{u,max u v,w} k S} {U : Table.{u,max u v,t} k T}

private def nativeKellerUnaryRawEval21 {a b : T} {r : ℤ} (f : TermsAt U r) (n : ℤ)
    (W : Walk U a b) : (U.hom a b).X n :=
  if h : W.deg+r=n then f W h else 0

private theorem nativeKellerUnaryRawEval_read21 {a b : T} {r n : ℤ} (f : TermsAt U r)
    (W : Walk U a b) (e : W.deg+r=n) : nativeKellerUnaryRawEval21 f n W = f W e :=
  dif_pos e

private theorem nativeKellerUnaryAppend_assoc21 {a b c d : T}
    (x : Walk U c d) (y : Walk U b c) (z : Walk U a b) :
    (x.append y).append z=x.append (y.append z) := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (Walk.cons a) ih

private theorem nativeKellerUnaryAppend_nilRight21 {a b : T}
    (w : Walk U a b) : w.append (.nil a)=w := by
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg (Walk.cons x) ih

private theorem nativeKellerUnaryTwist_neg21 {V : Type h} [AddCommGroup V] (i : ℤ) (x : V) :
    twist i (-x) = -twist i x := by
  unfold twist
  split <;> rfl

private theorem nativeKellerUnaryHead_sign21 {V : Type h} [AddCommGroup V]
    (q a d e : ℤ) (z : V) :
    -twist q (twist (a+(1-e)) (-twist (d+e) z)) = twist a (-(-twist (d+(q+1)) z)) := by
  calc
    _ = twist q (twist (a+(1-e)) (twist (d+e) z)) := by
      rw [nativeKellerUnaryTwist_neg21 (a+(1-e)),nativeKellerUnaryTwist_neg21 q,neg_neg]
    _ = twist (q+((a+(1-e))+(d+e))) z :=
      (congrArg (twist q) (DiagonalRight.twist_sum (a+(1-e)) (d+e) z).symm).trans
        (DiagonalRight.twist_sum q ((a+(1-e))+(d+e)) z).symm
    _ = twist (a+(d+(q+1))) z := congrArg (fun j : ℤ => twist j z) (by omega)
    _ = _ := by rw [DiagonalRight.twist_sum a,neg_neg]

private theorem nativeKellerUnaryHead_raw21 (G : N.Embedding U) {x y : S} {a b : T}
    {p q n : ℤ} (f : TermsAt U (q+1)) (hf : Multilinear f) (δ α : ℤ)
    (v : Walk U (G.obj y) b) (u : Walk U a (G.obj x)) (a₀ : (N.hom x y).X p)
    (h : v.deg+(p-1+u.deg)+(q+1)+1=n) :
    let g := G.push x y p a₀
    let g' := G.push x y (p+1) (-twist (v.deg+δ) ((N.hom x y).d p a₀))
    (-twist q (twist (α+(1-δ)) (nativeKellerUnaryRawEval21 f n (v.append (Walk.cons g' u))))) =
      twist α (-inside f v g u h) := by
  intro g g'
  let y' := (N.hom x y).d p a₀
  let g₀ := G.push x y (p+1) y'
  have e : v.deg+((p+1)-1+u.deg)+(q+1)=n := by omega
  let Z : (U.hom a b).X n := Slot f v u e g₀
  obtain ⟨C,hC⟩ := hf v u e
  have hg : g'= -twist (v.deg+δ) g₀ := by
    change G.push x y (p+1) (-twist (v.deg+δ) y') = _
    rw [map_neg,twist_map]
  have hEdit : nativeKellerUnaryRawEval21 f n (v.append (Walk.cons g' u)) =
      -twist (v.deg+δ) Z := by
    calc
      _ = Slot f v u e g' := nativeKellerUnaryRawEval_read21 f _ (by rwa [deg_append,deg_cons])
      _ = C g' := hC g'
      _ = -twist (v.deg+δ) (C g₀) := by rw [hg,map_neg,twist_map]
      _ = _ := congrArg (fun W : (U.hom a b).X n => -twist (v.deg+δ) W) (hC g₀).symm
  have hb : (U.hom (G.obj x) (G.obj y)).d p g=g₀ := (Table.Graph.map_d G a₀).symm
  have hInside : inside f v g u h= -twist (v.deg+(q+1)) Z :=
    congrArg (fun W => -twist (v.deg+(q+1)) (Slot f v u e W)) hb
  rw [hEdit,hInside]
  exact nativeKellerUnaryHead_sign21 q α v.deg δ Z

theorem nativeKellerUnaryReads_rawPrefix21 (G : N.Embedding U) {x y : S} {a b : T} {q n : ℤ}
    (f : TermsAt U (q+1)) (hf : Multilinear f) (δ α : ℤ)
    (s : NativeHochShape31 S x y) (u : Walk U a (G.obj x)) :
    ∀ (t : nativeHochTuple31 N s) (v : Walk U (G.obj y) b)
      (h : v.deg+((nativeHochFill31 N s t).map G).deg+u.deg+(q+1)+1=n),
    ((nativeKellerSideUnaryReads21 N s t (v.deg+δ)).map (fun J =>
      -twist q (twist (α+(1-δ)) (nativeKellerUnaryRawEval21 f n
        (v.append (((nativeHochFill31 N J.face.target J.values).map G).append u)))))) =
      (rawKellerWalkPrefixUnaryRows21 f v ((nativeHochFill31 N s t).map G) u h).map
        (fun Z => twist α (-Z)) := by
  induction s with
  | nil =>
    intro t v h
    rfl
  | @cons y z p s ih =>
    intro t v h
    let a₀ : (N.hom y z).X p := t.1
    let t₀ : nativeHochTuple31 N s := t.2
    let g := G.push y z p a₀
    let w := (nativeHochFill31 N s t₀).map G
    let v' := v.append (Walk.cons g (.nil (G.obj y)))
    let Eval (W : Walk U a b) := -twist q (twist (α+(1-δ)) (nativeKellerUnaryRawEval21 f n W))
    let e₀ (J : NativeKellerSideFaceRead21 N (.cons (z:=z) p s) (a₀,t₀)) :=
      Eval (v.append (((nativeHochFill31 N J.face.target J.values).map G).append u))
    let e₁ (J : NativeKellerSideFaceRead21 N s t₀) :=
      Eval (v'.append (((nativeHochFill31 N J.face.target J.values).map G).append u))
    have h₀ : v.deg+(p-1+w.deg)+u.deg+(q+1)+1=n := h
    have h₁ : v.deg+(p-1+(w.append u).deg)+(q+1)+1=n := by rw [deg_append]; omega
    have h₂ : v'.deg+w.deg+u.deg+(q+1)+1=n := by
      dsimp only [v']
      simp only [deg_append,deg_cons,deg_nil]
      omega
    have hd : v'.deg+δ=(v.deg+δ)+(p-1) := by
      dsimp only [v']
      simp only [deg_append,deg_cons,deg_nil]
      omega
    have hHead : e₀ (nativeKellerSideUnaryHeadRead21 N s (v.deg+δ) a₀ t₀) =
        twist α (-inside f v g (w.append u) h₁) :=
      nativeKellerUnaryHead_raw21 G f hf δ α v (w.append u) a₀ h₁
    have hEval : (fun J => e₀ (nativeKellerSideFaceReadPrepend21 N a₀ J)) = e₁ := by
      funext J
      exact congrArg Eval
        (nativeKellerUnaryAppend_assoc21 v (Walk.cons g (.nil (G.obj y)))
          (((nativeHochFill31 N J.face.target J.values).map G).append u)).symm
    have hRest : ((nativeKellerSideUnaryReads21 N s t₀ ((v.deg+δ)+(p-1))).map e₁) =
        (rawKellerWalkPrefixUnaryRows21 f v' w u h₂).map (fun Z => twist α (-Z)) := by
      rw [← hd]
      exact ih t₀ v' h₂
    change (nativeKellerSideUnaryReads21 N (.cons (z:=z) p s) (a₀,t₀) (v.deg+δ)).map e₀ =
      (rawKellerWalkPrefixUnaryRows21 f v (Walk.cons g w) u h₀).map (fun Z => twist α (-Z))
    rw [nativeKellerSideUnaryReads_cons21,List.map_cons,List.map_map,
      rawKellerWalkPrefixUnaryRows_cons21,List.map_cons]
    exact congrArg₂ List.cons hHead
      ((congrArg (fun ev => List.map ev (nativeKellerSideUnaryReads21 N s t₀ ((v.deg+δ)+(p-1)))) hEval).trans hRest)

private theorem nativeKellerUnaryRows_prefixNil21 {a b c : T} {r n : ℤ} (f : TermsAt U r)
    (u : Walk U a b) : ∀ (v : Walk U b c) (h : v.deg+u.deg+r+1=n),
      rawKellerWalkUnaryRows21 f v u h = rawKellerWalkPrefixUnaryRows21 f v u (.nil a)
        (by simpa only [deg_nil,add_zero] using h) := by
  induction u with
  | nil =>
    intro v h
    rfl
  | @cons b c' p x u ih =>
    intro v h
    let v' := v.append (Walk.cons x (.nil b))
    have hh : v'.deg+u.deg+r+1=n := by
      dsimp only [v']
      simp only [deg_append,deg_cons,deg_nil]
      rw [deg_cons] at h
      omega
    have hInside (z z' : Walk U a b) (h : v.deg+(p-1+z.deg)+r+1=n) (h' : v.deg+(p-1+z'.deg)+r+1=n)
        (E : z=z') : inside f v x z h=inside f v x z' h' := by cases E; rfl
    rw [rawKellerWalkUnaryRows_cons21,rawKellerWalkPrefixUnaryRows_cons21]
    exact congrArg₂ List.cons
      (hInside u (u.append (.nil a)) h
        (by rw [nativeKellerUnaryAppend_nilRight21]; exact h) (nativeKellerUnaryAppend_nilRight21 u).symm)
      (ih v' hh)


section ActualMixed

variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedSignedAUnaryRoster_match21 {c a₁ : S} {b₀ b : T} {m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (s : NativeHochShape31 S c a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L s) (z : (M.hom b (F.obj c)).X m) (t : nativeHochTuple31 M u) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b,s,m,u⟩
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let X := nativeHochPureTensor31 (L:=L) s x
    let Y := z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u t
    let u₀ := nativeHochFill31 M u t
    let aBody := (nativeHochFill31 L s x).map (left F)
    let pRest := Walk.cons (L:=glue F) z (u₀.map (right F))
    let aStart := Walk.nil (L:=glue F) (Sum.inl a₁)
    let h : aStart.deg+aBody.deg+pRest.deg+(q+1)+1=n := by
      dsimp only [aStart,aBody,pRest,u₀,n,I,nativeGraphKellerCellOutDegree21]
      simp only [deg_nil,deg_cons,deg_map,nativeHochFill_deg31]
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let raw : List ((M.hom b₀ (F.obj a₁)).X n) :=
      rawKellerWalkPrefixUnaryRows21 (L:=glue F) (n:=n) g aStart aBody pRest h
    (nativeKellerBarSideUnaryFaces21 L s 0).map (fun J =>
      -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceFromA21 F I J) C (X ⊗ₜ[k] Y))) =
      raw.map (fun a => twist (nativeHochDeg31 s) (-a)) := by
  intro I n X Y u₀ aBody pRest aStart h g C raw
  let V := (M.hom b₀ (F.obj a₁)).X n
  let φ := nativeHochDeg31 s
  let typed (J : NativeKellerSideFaceRead21 L s x) : V :=
    -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceFromA21 F I J.face) C (X ⊗ₜ[k] Y))
  let read (J : NativeKellerSideFaceRead21 L s x) : V :=
    -twist q (twist (φ+1) (nativeKellerUnaryRawEval21 g n
      (literalMixedGraphWalk21 F (nativeHochFill31 L J.face.target J.values) z u₀)))
  have hTyped : typed=read := by
    funext J
    let K := nativeKellerMixedInternalFaceFromA21 F I J.face
    let W := literalMixedGraphWalk21 F (nativeHochFill31 L J.face.target J.values) z u₀
    let X' := nativeHochPureTensor31 (L:=L) J.face.target J.values
    let e := K.degree_match q
    have eW : W.deg+(q+1)=n :=
      ((congrArg (fun d : ℤ => d+(q+1)) (nativeGraphMixedCanonical_read_degree21 F J.face.target u J.values z t)).trans
        (nativeGraphKellerCellOutDegree_matches21 F K.target q)).trans e
    have hK : K.linear (X ⊗ₜ[k] Y)=X' ⊗ₜ[k] Y := by
      change TensorProduct.map J.face.linear LinearMap.id (X ⊗ₜ[k] Y) = _
      rw [TensorProduct.map_tmul,LinearMap.id_apply]
      exact congrArg (fun Z : nativeHochTensor31 L J.face.target => Z ⊗ₜ[k] Y) J.read
    have hRead : nativeKellerInteriorFaceHom21 F q I K C (X ⊗ₜ[k] Y) =
        twist (nativeHochDeg31 J.face.target) (g W eW) := by
      calc
        _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ K.target (K.linear (X ⊗ₜ[k] Y))) e :=
          nativeKellerInteriorFaceHom_read21 F q I K C (X ⊗ₜ[k] Y)
        _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ K.target (X' ⊗ₜ[k] Y)) e :=
          congrArg (fun Z => Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ K.target Z) e) hK
        _ = _ := nativeKellerMixedSignedRawCoeff_atDegree21 F R J.face.target u J.values z t e
    change -twist q (nativeKellerInteriorFaceHom21 F q I K C (X ⊗ₜ[k] Y)) =
      -twist q (twist (φ+1) (nativeKellerUnaryRawEval21 g n W))
    rw [hRead,nativeKellerUnaryRawEval_read21 g W eW,J.face.rises]
  have hRaw : ((nativeKellerSideUnaryReads21 L s x 0).map read) =
      raw.map (fun a => twist φ (-a)) :=
    nativeKellerUnaryReads_rawPrefix21 (left F) g
      ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).property 0 φ s pRest x aStart h
  rw [← nativeKellerSideUnaryReads_faces21 L s x 0,List.map_map]
  change (nativeKellerSideUnaryReads21 L s x 0).map typed = _
  rw [hTyped]
  exact hRaw

theorem nativeKellerMixedSignedBUnaryRoster_match21 {a a₁ : S} {b₀ b : T} {m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (s : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X m) (t : nativeHochTuple31 M s) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,m,s⟩
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let X := nativeHochPureTensor31 (L:=L) v x
    let Y := nativeHochPureTensor31 (L:=M) s t
    let v₀ := nativeHochFill31 L v x
    let bBody := (nativeHochFill31 M s t).map (right F)
    let bStart := literalMixedGraphWalk21 F v₀ z (.nil b)
    let h : bStart.deg+bBody.deg+(q+1)+1=n := by
      dsimp only [bStart,bBody,v₀,n,I,nativeGraphKellerCellOutDegree21]
      simp only [deg_nil,deg_map,literalMixedGraphWalk_degree21,nativeHochFill_deg31]
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let raw : List ((M.hom b₀ (F.obj a₁)).X n) := rawKellerWalkUnaryRows21 (L:=glue F) (n:=n) g bStart bBody h
    (nativeKellerBarSideUnaryFaces21 M s (nativeHochDeg31 v+m)).map (fun J =>
      -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceFromB21 F I J) C
        (X ⊗ₜ[k] (z ⊗ₜ[k] Y)))) =
      raw.map (fun a => twist (nativeHochDeg31 v) (-a)) := by
  intro I n X Y v₀ bBody bStart h g C raw
  let V := (M.hom b₀ (F.obj a₁)).X n
  let φ := nativeHochDeg31 v
  let d := nativeHochDeg31 v+m
  let typed (J : NativeKellerSideFaceRead21 M s t) : V :=
    -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceFromB21 F I J.face) C (X ⊗ₜ[k] (z ⊗ₜ[k] Y)))
  let read (J : NativeKellerSideFaceRead21 M s t) : V :=
    -twist q (twist φ (nativeKellerUnaryRawEval21 g n
      (literalMixedGraphWalk21 F v₀ z (nativeHochFill31 M J.face.target J.values))))
  have hTyped : typed=read := by
    funext J
    let K := nativeKellerMixedInternalFaceFromB21 F I J.face
    let W := literalMixedGraphWalk21 F v₀ z (nativeHochFill31 M J.face.target J.values)
    let Y' := nativeHochPureTensor31 (L:=M) J.face.target J.values
    let e := K.degree_match q
    have eW : W.deg+(q+1)=n :=
      ((congrArg (fun d : ℤ => d+(q+1)) (nativeGraphMixedCanonical_read_degree21 F v J.face.target x z J.values)).trans
        (nativeGraphKellerCellOutDegree_matches21 F K.target q)).trans e
    have hK : K.linear (X ⊗ₜ[k] (z ⊗ₜ[k] Y))=X ⊗ₜ[k] (z ⊗ₜ[k] Y') := by
      change (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id J.face.linear))
        (X ⊗ₜ[k] (z ⊗ₜ[k] Y)) = _
      simp only [TensorProduct.map_tmul,LinearMap.id_apply]
      exact congrArg (fun Z : nativeHochTensor31 M J.face.target => X ⊗ₜ[k] (z ⊗ₜ[k] Z)) J.read
    have hRead : nativeKellerInteriorFaceHom21 F q I K C (X ⊗ₜ[k] (z ⊗ₜ[k] Y)) =
        twist φ (g W eW) := by
      calc
        _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ K.target (K.linear (X ⊗ₜ[k] (z ⊗ₜ[k] Y)))) e :=
          nativeKellerInteriorFaceHom_read21 F q I K C (X ⊗ₜ[k] (z ⊗ₜ[k] Y))
        _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ K.target (X ⊗ₜ[k] (z ⊗ₜ[k] Y'))) e :=
          congrArg (fun Z => Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ K.target Z) e) hK
        _ = _ := nativeKellerMixedSignedRawCoeff_atDegree21 F R v J.face.target x z J.values e
    change -twist q (nativeKellerInteriorFaceHom21 F q I K C (X ⊗ₜ[k] (z ⊗ₜ[k] Y))) =
      -twist q (twist φ (nativeKellerUnaryRawEval21 g n W))
    rw [hRead,nativeKellerUnaryRawEval_read21 g W eW]
  let tailNil := Walk.nil (L:=glue F) (Sum.inr b₀)
  have h₀ : bStart.deg+bBody.deg+tailNil.deg+(q+1)+1=n :=
    by simpa only [tailNil,deg_nil,add_zero] using h
  have hδ : bStart.deg+1=d := by
    dsimp only [bStart,v₀,d]
    rw [literalMixedGraphWalk_degree21,nativeHochFill_deg31,deg_nil]
    omega
  let scanRead (J : NativeKellerSideFaceRead21 M s t) : V :=
    -twist q (twist (φ+(1-1)) (nativeKellerUnaryRawEval21 g n
      (bStart.append (((nativeHochFill31 M J.face.target J.values).map (right F)).append tailNil))))
  have hView : scanRead=read := by
    funext J
    let W := nativeHochFill31 M J.face.target J.values
    have hW : bStart.append ((W.map (right F)).append tailNil)=literalMixedGraphWalk21 F v₀ z W :=
      (congrArg bStart.append (nativeKellerUnaryAppend_nilRight21 (W.map (right F)))).trans
        (literalMixedGraphWalk_appendRight21 F v₀ z (.nil b) W).symm
    have he : φ+(1-1)=φ := by omega
    change -twist q (twist (φ+(1-1)) (nativeKellerUnaryRawEval21 g n
      (bStart.append ((W.map (right F)).append tailNil)))) =
      -twist q (twist φ (nativeKellerUnaryRawEval21 g n (literalMixedGraphWalk21 F v₀ z W)))
    rw [hW,he]
  have hRaw : (nativeKellerSideUnaryReads21 M s t (bStart.deg+1)).map scanRead =
      (show List V from rawKellerWalkPrefixUnaryRows21 (L:=glue F) (n:=n) g bStart bBody tailNil h₀).map (fun a => twist φ (-a)) :=
    nativeKellerUnaryReads_rawPrefix21 (right F) g
      ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).property 1 φ s tailNil t bStart h₀
  have hNil : raw = (show List V from rawKellerWalkPrefixUnaryRows21 (L:=glue F) (n:=n) g bStart bBody tailNil h₀) :=
    nativeKellerUnaryRows_prefixNil21 g bBody bStart h
  rw [hView,hδ,← hNil] at hRaw
  rw [← nativeKellerSideUnaryReads_faces21 M s t (nativeHochDeg31 v+m),List.map_map]
  change (nativeKellerSideUnaryReads21 M s t d).map typed = _
  rw [hTyped]
  exact hRaw

end ActualMixed

#print axioms nativeKellerUnaryReads_rawPrefix21
#print axioms nativeKellerMixedSignedAUnaryRoster_match21
#print axioms nativeKellerMixedSignedBUnaryRoster_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
