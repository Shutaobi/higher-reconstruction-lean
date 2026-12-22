import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedOldD21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedAtDegree21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphRawFaceRoster21

/-! On one literal A/P_F/B tensor, the independently constructed
output differential is the actual output part of old d. The
unmatched remainder is exactly the already fixed old signed
roster, now in the literal new Hom output fiber. No change to
that roster or assertion about its remaining comparison is made. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem literalMixedGraph_rawDiff_signedFaces_at21 {a a₁ : S} {b₀ b : T} {p r n n' : ℤ}
    (f : RawTerms31 (glue F) r) (v : Walk L a a₁)
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r=n) (e : n+1=n') :
    let W := literalMixedGraphWalk21 F v z u
    let hW : W.deg+r=n := by simpa only [W,literalMixedGraphWalk21,Walk.deg_append,Walk.deg_cons] using h
    let hR : (v.map (left F)).deg+(p-1+(u.map (right F)).deg)+r+1=n' := (congrArg (·+1) h).trans e
    (show (M.hom b₀ (F.obj a₁)).X n' from
      twist v.deg (rawCoeff31 (rawDiff31 (glue F) r f) W (n:=n') (by omega))) =
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
        ((M.hom b₀ (F.obj a₁)).d n (twist v.deg (rawCoeff31 f W hW))) e +
      ((rawKellerMixedRhsRoster21 F (rawCoeff31 f) v z u hR).map (fun x => twist v.deg (-x))).sum := by
  cases e
  exact literalMixedGraph_rawDiff_signedFaces21 F f v z u h

theorem nativeKellerMixedSignedOldD_outputPlusRawRoster21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let vv := nativeHochFill31 L v x
    let uu := nativeHochFill31 M u y
    let W := literalMixedGraphWalk21 F vv z uu
    let n := nativeGraphKellerCellOutDegree21 I q
    let n' := nativeGraphKellerCellOutDegree21 I (q+1)
    let e : n+1=n' := nativeKellerMixedOutputDegree21 I q
    let hW : W.deg+(q+1)=n :=
      (congrArg (fun i : ℤ => i+(q+1)) (nativeGraphMixedCanonical_read_degree21 F v u x z y)).trans
        (nativeGraphKellerCellOutDegree_matches21 F I q)
    let h0 : (vv.map (left F)).deg+(p-1+(uu.map (right F)).deg)+(q+1)=n := by
      simpa only [W,literalMixedGraphWalk21,Walk.deg_append,Walk.deg_cons] using hW
    let hR : (vv.map (left F)).deg+(p-1+(uu.map (right F)).deg)+(q+1)+1=n' := (congrArg (·+1) h0).trans e
    let f := (nativeHochActualTensorLinear31 (glue F) (q+1)).symm R
    let D := (nativeHochActualTensorCochain31 (glue F)).d (q+1) R
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let S₀ : (M.hom b₀ (F.obj a₁)).X n' :=
      ((rawKellerMixedRhsRoster21 F (rawCoeff31 f.val) vv z uu hR).map (fun a => twist (nativeHochDeg31 v) (-a))).sum
    nativeKellerMixedSignedHomEquiv21 F (q+1) ((nativeGraphEndpointSplit21 F ((q+1)+1) D).2.2) b₀ a₁ I A =
      nativeKellerMixedOutputD21 F q C b₀ a₁ I A + S₀ := by
  intro I A vv uu W n n' e hW h0 hR f D C S₀
  let dBare : (M.hom b₀ (F.obj a₁)).X n' :=
    Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
      ((M.hom b₀ (F.obj a₁)).d n (twist (nativeHochDeg31 v) (rawCoeff31 f.val W hW))) e
  let rBare : (M.hom b₀ (F.obj a₁)).X n' :=
    twist (nativeHochDeg31 v) (rawCoeff31 (rawDiff31 (glue F) (q+1) f.val) W (n:=n') (by omega))
  have hLeft : nativeKellerMixedSignedHomEquiv21 F (q+1)
      ((nativeGraphEndpointSplit21 F ((q+1)+1) D).2.2) b₀ a₁ I A = rBare :=
    nativeKellerMixedSignedOldD_read21 F R v u x z y
  have hOut : nativeKellerMixedOutputD21 F q C b₀ a₁ I A=dBare :=
    nativeKellerMixedSignedOutputD_match21 F R v u x z y
  have hv : vv.deg=nativeHochDeg31 v := nativeHochFill_deg31 v x
  have hRaw := literalMixedGraph_rawDiff_signedFaces_at21 F f.val vv z uu h0 e
  rw [hv] at hRaw
  have hSum : rBare=dBare+S₀ := hRaw
  exact hLeft.trans (hSum.trans (congrArg (fun a : (M.hom b₀ (F.obj a₁)).X n' => a+S₀) hOut.symm))

#print axioms nativeKellerMixedSignedOldD_outputPlusRawRoster21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
