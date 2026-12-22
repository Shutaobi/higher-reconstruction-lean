import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedIndependentD21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedOldDOutputPlusRoster21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedInternalHomSumSplit21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldBSuffixRightExterior21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftExteriorZeroExtension21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamZeroExtension21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedMiddleCompare21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSideUnaryRosterMatch21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedPureARosterMatch21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedPureBRosterMatch21

/-! The actual comparison on the literal mixed zero extension.
The old and independent new d are evaluated at the same A/P_F/B
input, same end objects and same output degree. The only
reassociation is of sums of the existing already identified
faces; the independently defined differential is unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedIndependentD_matchPure21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (C₀ : NativeGraphMixedCoeffs21 F (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    let R := (nativeGraphEndpointSplit21 F (q+1)).symm (0,(0,C₀))
    let D := (nativeHochActualTensorCochain31 (glue F)).d (q+1) R
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    nativeKellerMixedSignedHomEquiv21 F (q+1) ((nativeGraphEndpointSplit21 F ((q+1)+1) D).2.2) b₀ a₁ I A =
      nativeKellerMixedIndependentD21 F q C b₀ a₁ I A := by
  intro R D C I A
  let n := nativeGraphKellerCellOutDegree21 I (q+1)
  let V := (M.hom b₀ (F.obj a₁)).X n
  let f := (nativeHochActualTensorLinear31 (glue F) (q+1)).symm R
  let g : TermsAt (glue F) (q+1) := rawCoeff31 f.val
  let vv := nativeHochFill31 L v x
  let uu := nativeHochFill31 M u y
  let vl := vv.map (left F)
  let ur := uu.map (right F)
  let W := literalMixedGraphWalk21 F vv z uu
  let aStart := Walk.nil (L:=glue F) (Sum.inl a₁)
  let pRest : Walk (glue F) (Sum.inr b₀) (Sum.inl a) :=
    Walk.cons (L:=glue F)
      (show ((glue F).hom (Sum.inr b) (Sum.inl a)).X p from z) ur
  let bStart := literalMixedGraphWalk21 F vv z (.nil b)
  have h : vl.deg+(p-1+ur.deg)+(q+1)+1=n := by
    dsimp only [vl,ur,vv,uu,n,I,nativeGraphKellerCellOutDegree21]
    rw [Walk.deg_map,Walk.deg_map,nativeHochFill_deg31,nativeHochFill_deg31]
    omega
  have hW : W.deg+(q+1)+1=n := by
    rw [show W=vl.append pRest from rfl,Walk.deg_append]
    exact h
  have hA : aStart.deg+vl.deg+pRest.deg+(q+1)+1=n := by
    change 0+vl.deg+(p-1+ur.deg)+(q+1)+1=n
    omega
  have hB : bStart.deg+ur.deg+(q+1)+1=n := by
    rw [show bStart=vl.append (Walk.cons (L:=glue F) z (.nil (Sum.inr b))) from rfl,
      Walk.deg_append,Walk.deg_cons,Walk.deg_nil]
    omega
  let φ (a : V) := twist (nativeHochDeg31 v) (-a)
  let ev (J : NativeKellerMixedInternalFace21 F I) : V :=
    -twist q (nativeKellerInteriorFaceHom21 F q I J C A)
  let dP : V := nativeKellerMixedOutputD21 F q C b₀ a₁ I A
  let dL : V := nativeKellerMixedLeftOuterD21 F q C b₀ a₁ I A
  let dR : V := nativeKellerMixedRightOuterD21 F q C b₀ a₁ I A
  let dI : V := nativeKellerMixedInternalHomBoundary21 F q C b₀ a₁ I A
  let AU : V := ((nativeKellerBarSideUnaryFaces21 L v 0).map (fun J =>
    ev (nativeKellerMixedInternalFaceFromA21 F I J))).sum
  let AM : V := ((nativeKellerBarSideMergeFaces21 L v 0).map (fun J =>
    ev (nativeKellerMixedInternalFaceFromA21 F I J))).sum
  let BU : V := ((nativeKellerBarSideUnaryFaces21 M u (nativeHochDeg31 v+p)).map (fun J =>
    ev (nativeKellerMixedInternalFaceFromB21 F I J))).sum
  let BM : V := ((nativeKellerBarSideMergeFaces21 M u (nativeHochDeg31 v+p)).map (fun J =>
    ev (nativeKellerMixedInternalFaceFromB21 F I J))).sum
  let LS : V := ((nativeKellerMixedLeftSeamFaces21 F I).map ev).sum
  let RS : V := ((nativeKellerMixedRightSeamFaces21 F I).map ev).sum
  let PM : V := ev (nativeKellerMixedInternalFaceMiddleD21 F I)
  let f₀ : V := front (L:=glue F) (n:=n) g W hW
  let f₁ : V := inside (L:=glue F) (n:=n) g vl z ur h
  let f₂ : V := following (L:=glue F) (n:=n) g vl z ur h
  let scanA : List V := rawKellerWalkScanPrefixFaces21 (L:=glue F) g aStart vl pRest hA
  let scanB : List V := rawKellerWalkScanFaces21 (L:=glue F) g bStart ur hB
  let S₀ : V := (scanA.map φ).sum
  let S₁ : V := (scanB.map φ).sum
  let raw : List V := rawKellerMixedRhsRoster21 F g vv z uu h
  have hLeft : dL=φ f₀ :=
    nativeKellerMixedSignedLeftExterior_onZeroExtension21 F C₀ v u z y x
  have hP : PM=φ f₁ := nativeKellerMixedSignedMiddleFace_match21 F R v u x z y
  have hRight : RS=φ f₂ :=
    nativeKellerMixedSignedRightSeam_onZeroExtension21 F C₀ v u x z y
  let oldAU : V := ((rawKellerWalkPrefixUnaryRows21 (L:=glue F) g aStart vl pRest hA).map φ).sum
  let oldAM : V := ((rawKellerWalkPrefixPurePairRows21 (L:=glue F) g aStart vl pRest hA).map φ).sum
  let oldBU : V := ((rawKellerWalkUnaryRows21 (L:=glue F) g bStart ur hB).map φ).sum
  let oldBM : V := ((rawKellerWalkPurePairRows21 (L:=glue F) g bStart ur hB).map φ).sum
  have hAU : AU=oldAU :=
    congrArg (fun l : List V => l.sum) (nativeKellerMixedSignedAUnaryRoster_match21 F R v u x z y)
  have hAM : AM=oldAM :=
    congrArg (fun l : List V => l.sum) (nativeKellerMixedSignedPureARoster_match21 F R v u x z y)
  have hBU : BU=oldBU :=
    congrArg (fun l : List V => l.sum) (nativeKellerMixedSignedBUnaryRoster_match21 F R v u x z y)
  have hBM : BM=oldBM :=
    congrArg (fun l : List V => l.sum) (nativeKellerMixedSignedPureBRoster_match21 F R v u x z y)
  have hOldA : S₀=oldAU+oldAM+LS :=
    nativeKellerMixedOldA_prefixSum_matchLeftSeam21 F R v u z y x
  have hOldB : S₁=oldBU+oldBM+dR :=
    nativeKellerMixedOldB_suffixSum_matchRightExterior21 F R v u x z y
  have hRawRead : raw=f₀ :: (scanA ++ (f₁ :: f₂ :: scanB)) := rfl
  have hPieces : (raw.map φ).sum = φ f₀+(S₀+(φ f₁+(φ f₂+S₁))) := by
    rw [hRawRead]
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    rfl
  have hInt : dI=(AU+(AM+LS))+(PM+(RS+(BU+BM))) :=
    nativeKellerMixedInternalHomBoundary_splits21 F q C I A
  have hOld : nativeKellerMixedSignedHomEquiv21 F (q+1)
      ((nativeGraphEndpointSplit21 F ((q+1)+1) D).2.2) b₀ a₁ I A=dP+(raw.map φ).sum :=
    nativeKellerMixedSignedOldD_outputPlusRawRoster21 F R v u x z y
  calc
    _ = dP+(raw.map φ).sum := hOld
    _ = dP+(φ f₀+(S₀+(φ f₁+(φ f₂+S₁)))) := congrArg (dP+·) hPieces
    _ = dP+dL+dI+dR := by
      rw [←hLeft,←hP,←hRight,hOldA,hOldB,←hAU,←hAM,←hBU,←hBM,hInt]
      simp only [add_assoc]
    _ = _ := (nativeKellerMixedIndependentD_read21 F q C I A).symm

#print axioms nativeKellerMixedIndependentD_matchPure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
