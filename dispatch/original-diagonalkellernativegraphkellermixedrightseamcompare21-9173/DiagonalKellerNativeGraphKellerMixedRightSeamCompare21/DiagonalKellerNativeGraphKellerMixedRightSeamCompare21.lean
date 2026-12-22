import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedAtDegree21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSeamCollapse21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedFaceSum21

/-! The actual P_F/right-B coefficient face on the very same
homogeneous tensor equals the signed original collapse. The
partially evaluated coefficient is constructed on the actual
new cut and degree m+p, without an extra chosen seam reader. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMixedSeamTargetCap21 {b₀ : T} {a₁ : S}
    (K : NativeGraphKellerIndex21 b₀ a₁) (q : ℤ) {n : ℤ}
    (e : nativeGraphKellerCellOutDegree21 K q=n)
    (X : nativeHochTensor31 L K.aPrefix) (Y : nativeHochTensor31 M K.bSuffix)
    (C : NativeGraphKellerLiteralHomProduct21 F q) :
    (M.hom K.cutB (F.obj K.cutA)).X K.middleDegree →ₗ[k] (M.hom b₀ (F.obj a₁)).X n :=
  let U := (M.hom K.cutB (F.obj K.cutA)).X K.middleDegree
  let B := nativeHochTensor31 M K.bSuffix
  let E : U →ₗ[k] NativeGraphKellerCellInput21 F K :=
    (TensorProduct.mk k (nativeHochTensor31 L K.aPrefix) (U ⊗[k] B) X).comp
      ((TensorProduct.mk k U B).flip Y)
  Eq.ndrec (motive:=fun j => U →ₗ[k] (M.hom b₀ (F.obj a₁)).X j) ((C b₀ a₁ K).comp E) e

theorem nativeKellerMixedSeamTargetCap_read21 {b₀ : T} {a₁ : S}
    (K : NativeGraphKellerIndex21 b₀ a₁) (q : ℤ) {n : ℤ}
    (e : nativeGraphKellerCellOutDegree21 K q=n)
    (X : nativeHochTensor31 L K.aPrefix) (Y : nativeHochTensor31 M K.bSuffix)
    (C : NativeGraphKellerLiteralHomProduct21 F q) (z : (M.hom K.cutB (F.obj K.cutA)).X K.middleDegree) :
    nativeKellerMixedSeamTargetCap21 F K q e X Y C z =
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ K (X ⊗ₜ[k] (z ⊗ₜ[k] Y))) e := by
  cases e
  rfl

theorem nativeKellerMixedSignedRightSeam_match21 {a a₁ : S} {b₀ b₁ b₂ : T} {m p q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b₁)
    (x : nativeHochTuple31 L v) (z : (M.hom b₂ (F.obj a)).X m)
    (b : (M.hom b₁ b₂).X p) (y : nativeHochTuple31 M u) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b₂,v,m,.cons (z:=b₂) p u⟩
    let J := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v u m p
    let X := nativeHochPureTensor31 (L:=L) v x
    let Y := nativeHochPureTensor31 (L:=M) u y
    let A : NativeGraphKellerCellInput21 F I := X ⊗ₜ[k] (z ⊗ₜ[k] (b ⊗ₜ[k] Y))
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let vv := nativeHochFill31 L v x
    let uu := nativeHochFill31 M u y
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let h : (vv.map (left F)).deg+(m-1+(p-1+(uu.map (right F)).deg))+(q+1)+1=n := by
      dsimp only [vv,uu,n,I,nativeGraphKellerCellOutDegree21]
      rw [Walk.deg_map,Walk.deg_map,nativeHochFill_deg31,nativeHochFill_deg31]
      change nativeHochDeg31 v+(m-1+(p-1+nativeHochDeg31 u))+(q+1)+1 =
        (nativeHochDeg31 v+(m+(p-1+nativeHochDeg31 u)))+(q+1)
      omega
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2);
    -twist q (nativeKellerInteriorFaceHom21 F q I J C A) =
      twist (nativeHochDeg31 v)
        (-collapse g (vv.map (left F)) z ((right F).push b₁ b₂ p b) (uu.map (right F)) h) := by
  intro I J X Y A n vv uu g h C
  let c := nativeKellerMixedSeamTargetCap21 F J.target q (J.degree_match q) X Y C
  have hv : vv.deg=nativeHochDeg31 v := nativeHochFill_deg31 v x
  have cRead (z' : (M.hom b₁ (F.obj a)).X (m+p)) :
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
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J.target (X ⊗ₜ[k] (z' ⊗ₜ[k] Y)))
          (J.degree_match q) := nativeKellerMixedSeamTargetCap_read21 F J.target q (J.degree_match q) X Y C z'
      _ = twist (nativeHochDeg31 v) (g (literalMixedGraphWalk21 F vv z' uu) hW) :=
        nativeKellerMixedSignedRawCoeff_atDegree21 F R v u x z' y (J.degree_match q)
      _ = _ := congrArg (fun d => twist d (g (literalMixedGraphWalk21 F vv z' uu) hW)) hv.symm
  let s : (M.hom b₁ (F.obj a)).X (m+p) :=
    twist (nativeHochDeg31 v) (twist m (M.m (rfl : m+p=m+p) z b))
  have hJ : J.linear A=X ⊗ₜ[k] (s ⊗ₜ[k] Y) :=
    nativeKellerMixedRightTensorAction_tmul21 F v u X z b Y
  have hFace : nativeKellerInteriorFaceHom21 F q I J C A = c s := by
    calc
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J.target (J.linear A))
          (J.degree_match q) := nativeKellerInteriorFaceHom_read21 F q I J C A
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J.target (X ⊗ₜ[k] (s ⊗ₜ[k] Y)))
          (J.degree_match q) := congrArg (fun H => Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
            (C b₀ a₁ J.target H) (J.degree_match q)) hJ
      _ = _ := (nativeKellerMixedSeamTargetCap_read21 F J.target q (J.degree_match q) X Y C s).symm
  have hTerm : nativeKellerMixedRightHomTerm21 F (nativeHochDeg31 v) q c z b = -twist q (c s) :=
    congrArg (fun t : (M.hom b₁ (F.obj a)).X (m+p) => -twist q (c (twist (nativeHochDeg31 v) t)))
      (nativeKellerMixedRightAction_tmul21 F z b)
  have hOld := literalMixedGraphKellerRightCollapse21 F g vv z b uu h c cRead
  rw [hv] at hOld
  exact (congrArg (fun Z : (M.hom b₀ (F.obj a₁)).X n => -twist q Z) hFace).trans
    (hTerm.symm.trans hOld.symm)

#print axioms nativeKellerMixedSeamTargetCap_read21
#print axioms nativeKellerMixedSignedRightSeam_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
