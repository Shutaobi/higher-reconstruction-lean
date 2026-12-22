import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamCompare21
import HigherReconstruction.DiagonalKellerLiteralMixedZeroEmptyExterior21

/-! The same old P-following term for every actual right shape
on the mixed zero extension. A nonempty right side is the
original collapse with its first B arrow. In the empty case it
would read a pure-A coefficient, which the same extension makes
zero. This matches the existing typed seam list with no new data. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedSignedRightSeam_onZeroExtension21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (C₀ : NativeGraphMixedCoeffs21 F (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) :
    ∀ (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u),
    let R := (nativeGraphEndpointSplit21 F (q+1)).symm (0,(0,C₀))
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let vv := nativeHochFill31 L v x
    let uu := nativeHochFill31 M u y
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let h : (vv.map (left F)).deg+(p-1+(uu.map (right F)).deg)+(q+1)+1=n := by
      dsimp only [vv,uu,n,I,nativeGraphKellerCellOutDegree21]
      rw [Walk.deg_map,Walk.deg_map,nativeHochFill_deg31,nativeHochFill_deg31]
      omega
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    ((nativeKellerMixedRightSeamFaces21 F I).map (fun J =>
      -twist q (nativeKellerInteriorFaceHom21 F q I J C A))).sum =
      twist (nativeHochDeg31 v) (-following (L:=glue F) (n:=n) g (vv.map (left F)) z (uu.map (right F)) h) := by
  cases u with
  | nil =>
    intro z y R I A n vv uu g h C
    have he : nativeKellerMixedRightSeamFaces21 F I=[] := rfl
    have hz : (show (M.hom b₀ (F.obj a₁)).X n from
        following (L:=glue F) (n:=n) g (vv.map (left F)) z (uu.map (right F)) h)=0 :=
      nativeKellerMixedZeroExtension_finalEmptyB21 F C₀ vv z h
    rw [he,List.map_nil,List.sum_nil]
    have ht : 0 = twist (nativeHochDeg31 v) (-(0 : (M.hom b₀ (F.obj a₁)).X n)) := by
      rw [neg_zero]
      unfold twist
      split <;> simp
    exact ht.trans (congrArg (fun c : (M.hom b₀ (F.obj a₁)).X n =>
      twist (nativeHochDeg31 v) (-c)) hz.symm)
  | cons p₁ u =>
    intro z y R I A n vv uu g h C
    let b' := y.1
    let y' : nativeHochTuple31 M u := y.2
    let u' := nativeHochFill31 M u y'
    let mb := (right F).push _ _ p₁ b'
    let J : NativeKellerMixedInternalFace21 F I := nativeKellerMixedRightSeamFace21 F v u p p₁
    have hList : nativeKellerMixedRightSeamFaces21 F I=[J] :=
      nativeKellerMixedRightSeamFaces_cons21 F v u p p₁
    have h' : (vv.map (left F)).deg+(p-1+(p₁-1+(u'.map (right F)).deg))+(q+1)+1=n := h
    have hFace : (show (M.hom b₀ (F.obj a₁)).X n from
        following (L:=glue F) (n:=n) g (vv.map (left F)) z (uu.map (right F)) h) =
        collapse (L:=glue F) g (vv.map (left F)) z mb (u'.map (right F)) h' :=
      rfl
    have hSeam : (-twist q (nativeKellerInteriorFaceHom21 F q I J C A)) =
        twist (nativeHochDeg31 v)
          (-collapse (L:=glue F) g (vv.map (left F)) z mb (u'.map (right F)) h') :=
      nativeKellerMixedSignedRightSeam_match21 F R v u x z b' y'
    rw [hList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact hSeam.trans (congrArg (fun c : (M.hom b₀ (F.obj a₁)).X n =>
      twist (nativeHochDeg31 v) (-c)) hFace.symm)

#print axioms nativeKellerMixedSignedRightSeam_onZeroExtension21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
