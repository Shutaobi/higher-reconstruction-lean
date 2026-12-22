import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedInternalFaces21

/-! Evaluate the already fixed internal differential on one
literal mixed input. The seven summands are its existing A/B
unary and merge rosters, the two actual seams and the single
unsuspended P_F unary face. No old graph d is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem nativeKellerInternalTypedSignedSum21 {V : Type h} [AddCommGroup V] {X : Type*}
    (q : ℤ) (g : X → V) (l : List X) :
    ((l.map (fun a => -twist q (g a))).sum)=-twist q ((l.map g).sum) := by
  have hz : -twist q (0 : V)=0 := by
    unfold twist
    split <;> simp
  have ha (x y : V) : -twist q (x+y)=-twist q x + -twist q y := by
    unfold twist
    split <;> abel
  induction l with
  | nil => exact hz.symm
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,ha]

theorem nativeKellerMixedInternalHomBoundary_splits21 {b₀ : T} {a₁ : S}
    (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (I : NativeGraphKellerIndex21 b₀ a₁) (x : NativeGraphKellerCellInput21 F I) :
    let ev (J : NativeKellerMixedInternalFace21 F I) := -twist q (nativeKellerInteriorFaceHom21 F q I J C x)
    let d := nativeHochDeg31 I.aPrefix+I.middleDegree
    let AU := (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map (fun J =>
      ev (nativeKellerMixedInternalFaceFromA21 F I J))
    let AM := (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map (fun J =>
      ev (nativeKellerMixedInternalFaceFromA21 F I J))
    let BU := (nativeKellerBarSideUnaryFaces21 M I.bSuffix d).map (fun J =>
      ev (nativeKellerMixedInternalFaceFromB21 F I J))
    let BM := (nativeKellerBarSideMergeFaces21 M I.bSuffix d).map (fun J =>
      ev (nativeKellerMixedInternalFaceFromB21 F I J))
    let LS := (nativeKellerMixedLeftSeamFaces21 F I).map ev
    let RS := (nativeKellerMixedRightSeamFaces21 F I).map ev
    nativeKellerMixedInternalHomBoundary21 F q C b₀ a₁ I x =
      (AU.sum+(AM.sum+LS.sum))+
        (ev (nativeKellerMixedInternalFaceMiddleD21 F I)+(RS.sum+(BU.sum+BM.sum))) := by
  intro ev d AU AM BU BM LS RS
  let V := (M.hom b₀ (F.obj a₁)).X (nativeGraphKellerCellOutDegree21 I (q+1))
  let old (J : NativeKellerMixedInternalFace21 F I) : V :=
    Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J.target (J.linear x)) (J.degree_match q)
  let faces := nativeKellerMixedInternalFaces21 F I
  have hg : (fun J => -twist q (old J))=ev := by
    funext J
    exact congrArg (fun Y : V => -twist q Y) (nativeKellerInteriorFaceHom_read21 F q I J C x).symm
  calc
    _ = -twist q ((faces.map old).sum) := nativeKellerMixedInternalHomBoundary_read21 F q C I x
    _ = ((faces.map (fun J => -twist q (old J))).sum) := (nativeKellerInternalTypedSignedSum21 q old faces).symm
    _ = (faces.map ev).sum := congrArg (fun f => (faces.map f).sum) hg
    _ = _ := by
      dsimp only [faces,d,AU,AM,BU,BM,LS,RS]
      simp only [nativeKellerMixedInternalFaces21,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        nativeKellerOrderedInterleave_map_sum21,List.map_map]
      rfl

#print axioms nativeKellerMixedInternalHomBoundary_splits21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
