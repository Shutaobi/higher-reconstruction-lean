import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedMiddleCap21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedFaceSum21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedAtDegree21

/-! Comparison of the actual independent P_F unary summand with
the original negative inside on the same literal one-P Walk.
The required post-unary coefficient is derived from the signed
reader at its actual higher middle degree, not postulated. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedSignedMiddleFace_match21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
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
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2);
    -twist q (nativeKellerInteriorFaceHom21 F q I (nativeKellerMixedInternalFaceMiddleD21 F I) C A) =
      twist (nativeHochDeg31 v) (-inside g (vv.map (left F)) z (uu.map (right F)) h) := by
  intro I A n vv uu g h C
  let J := nativeKellerMixedInternalFaceMiddleD21 F I
  let X := nativeHochPureTensor31 (L:=L) v x
  let Y := nativeHochPureTensor31 (L:=M) u y
  let c := nativeKellerMixedMiddleCap21 F I q X Y C
  have hd : vv.deg=nativeHochDeg31 v := nativeHochFill_deg31 v x
  have hC : ∀ z' : (M.hom b (F.obj a)).X (p+1),
      c z' = twist vv.deg (g (literalMixedGraphWalk21 F vv z' uu) (n:=n)
        (by
          rw [literalMixedGraphWalk_degree21]
          have hh := h
          rw [Walk.deg_map,Walk.deg_map] at hh
          omega)) := by
    intro z'
    have ht : (literalMixedGraphWalk21 F vv z' uu).deg+(q+1)=n := by
      rw [literalMixedGraphWalk_degree21]
      have hh := h
      rw [Walk.deg_map,Walk.deg_map] at hh
      omega
    calc
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J.target (X ⊗ₜ[k] (z' ⊗ₜ[k] Y)))
          (J.degree_match q) := nativeKellerMixedMiddleCap_read21 F I q X Y C z'
      _ = twist (nativeHochDeg31 v) (g (literalMixedGraphWalk21 F vv z' uu) ht) :=
        nativeKellerMixedSignedRawCoeff_atDegree21 F R v u x z' y (J.degree_match q)
      _ = _ := congrArg (fun d => twist d (g (literalMixedGraphWalk21 F vv z' uu) ht)) hd.symm
  have hJ : J.linear A = X ⊗ₜ[k] ((nativeKellerMixedMiddleSlotD21 F (nativeHochDeg31 v) p z) ⊗ₜ[k] Y) := by
    rw [nativeKellerMixedMiddleSlotD_apply21]
    exact nativeKellerMixedMiddleTensorD_pure21 F v u X z Y
  have hFace : nativeKellerInteriorFaceHom21 F q I J C A =
      c (nativeKellerMixedMiddleSlotD21 F (nativeHochDeg31 v) p z) := by
    calc
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J.target (J.linear A))
          (J.degree_match q) := nativeKellerInteriorFaceHom_read21 F q I J C A
      _ = Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
          (C b₀ a₁ J.target (X ⊗ₜ[k] ((nativeKellerMixedMiddleSlotD21 F (nativeHochDeg31 v) p z) ⊗ₜ[k] Y)))
          (J.degree_match q) :=
        congrArg (fun H => Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J.target H) (J.degree_match q)) hJ
      _ = _ := (nativeKellerMixedMiddleCap_read21 F I q X Y C
        (nativeKellerMixedMiddleSlotD21 F (nativeHochDeg31 v) p z)).symm
  have hOld := literalMixedGraphKellerMiddleUnary21 F g vv z uu h c hC
  rw [hd] at hOld
  exact (congrArg (fun Z : (M.hom b₀ (F.obj a₁)).X n => -twist q Z) hFace).trans hOld.symm

#print axioms nativeKellerMixedSignedMiddleFace_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
