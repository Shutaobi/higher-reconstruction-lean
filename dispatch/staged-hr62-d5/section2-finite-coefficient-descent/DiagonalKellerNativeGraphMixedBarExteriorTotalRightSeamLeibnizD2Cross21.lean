import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamLeibnizInner21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The same actual first-B seam Leibniz triple in the original
graded exterior total. The three first faces are listed in their
native interior order (P unary, P/B seam, B-head unary).
Both original exterior arrows and their grades j,r are fixed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightSeamTriple_middleReadCast21 {c a₁ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁)
    (N j r : ℤ) {s s' : ℤ} (e : s=s')
    (o : (L.hom a₁ a).X j)
    (q : NativeGraphKellerCellInput21 F (⟨c,b₁,vA,s,vB⟩ : NativeGraphKellerIndex21 b₀ a₁))
    (y : (M.hom b b₀).X r) :
    let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,vA,s,vB⟩
    let J' : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,vA,s',vB⟩
    nativeKellerMixedBarExteriorTotalRead21 F a b N J j r (o ⊗ₜ[k] (q ⊗ₜ[k] y)) =
      nativeKellerMixedBarExteriorTotalRead21 F a b N J' j r
        (o ⊗ₜ[k] (nativeKellerMixedRightSeamMiddleFiberCast21 F vA vB e q ⊗ₜ[k] y)) := by
  cases e
  rfl

private theorem totalRightSeamTriple_carry21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (q : NativeGraphKellerCellInput21 F I) (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorCarryInside21 F a b I J j r (o ⊗ₜ[k] (q ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((J.linear q) ⊗ₜ[k] y) := by
  simp only [nativeKellerMixedBarExteriorCarryInside21,TensorProduct.map_tmul,LinearMap.id_apply]

private theorem totalRightSeamTriple_twice21 {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (j : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X) :
    (twist j g) ((twist j f) x)=g (f x) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply,map_neg,neg_neg]

private theorem totalRightSeamTriple_readPair21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (U : NativeKellerMixedInternalFace21 F i.inner) (V : NativeKellerMixedInternalFace21 F U.target)
    (o : (L.hom i.leftEnd a).X i.leftDegree) (q : NativeGraphKellerCellInput21 F i.inner)
    (y : (M.hom b i.rightEnd).X i.rightDegree) :
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let g := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f.target V
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear (o ⊗ₜ[k] (q ⊗ₜ[k] y))) =
      nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) V.target i.leftDegree i.rightDegree
        (o ⊗ₜ[k] ((V.linear (U.linear q)) ⊗ₜ[k] y)) := by
  intro f g
  let j := i.leftDegree
  let r := i.rightDegree
  let raw₀ := nativeKellerMixedBarExteriorCarryInside21 F a b i.inner U j r
  let raw₁ := nativeKellerMixedBarExteriorCarryInside21 F a b U.target V j r
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) V.target j r
  let x : NativeKellerMixedBarGradedExteriorCell21 F a b n i := o ⊗ₜ[k] (q ⊗ₜ[k] y)
  have hRaw : raw₁ (raw₀ x)=o ⊗ₜ[k] ((V.linear (U.linear q)) ⊗ₜ[k] y) :=
    (congrArg raw₁ (totalRightSeamTriple_carry21 F a b i.inner U j r o q y)).trans
      (totalRightSeamTriple_carry21 F a b U.target V j r o (U.linear q) y)
  have hRead : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x) =
      read ((twist j raw₁) ((twist j raw₀) x)) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalInteriorRead21 F a b (n+1) f.target V) (f.linear x)
  exact hRead.trans (congrArg read ((totalRightSeamTriple_twice21 j raw₀ raw₁ x).trans hRaw))

theorem nativeKellerMixedBarExteriorTotalRightSeamLeibniz_cross21 {n : ℤ}
    {c a₁ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let U := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m p
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let W := nativeKellerMixedInternalFaceFromB21 F I
      (nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 vA+m) p)
    let UP := nativeKellerMixedInternalFaceMiddleD21 F U.target
    let VU := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB (m+1) p
    let WU := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m (p+1)
    let fU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fV := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fW := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i W
    let fUP := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fU.target UP
    let fVU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fV.target VU
    let fWU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fW.target WU
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fVU).comp fV.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fUP).comp fU.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fWU).comp fW.linear=0 := by
  intro I i U V W UP VU WU fU fV fW fUP fVU fWU
  let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,vA,(m+p)+1,vB⟩
  let SP : NativeGraphKellerCellInput21 F U.target →ₗ[k] NativeGraphKellerCellInput21 F J := UP.linear
  let eP : (m+1)+p=(m+p)+1 := by omega
  let eB : m+(p+1)=(m+p)+1 := (add_assoc m p 1).symm
  let TP := nativeKellerMixedRightSeamMiddleFiberCast21 F vA vB eP
  let TB := nativeKellerMixedRightSeamMiddleFiberCast21 F vA vB eB
  let N := (n+1)+1
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o v z w y x
  let q : NativeGraphKellerCellInput21 F I :=
    nativeHochPureTensor31 (L:=L) vA v ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix w)
  let E := NativeGraphKellerCellInput21 F J
  let R := (M.hom b b₀).X r
  let read : E →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b N :=
    (nativeKellerMixedBarExteriorTotalRead21 F a b N J j r).comp
      ((TensorProduct.mk k ((L.hom a₁ a).X j) (E ⊗[k] R) o).comp ((TensorProduct.mk k E R).flip y))
  let tP : E := TP (VU.linear (V.linear q))
  let tS : E := SP (U.linear q)
  let tB : E := TB (WU.linear (W.linear q))
  have hV : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fVU (fV.linear x)=read tP :=
    (totalRightSeamTriple_readPair21 F a b n i V VU o q y).trans
      (totalRightSeamTriple_middleReadCast21 F a b vA vB N j r eP o (VU.linear (V.linear q)) y)
  have hU : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fUP (fU.linear x)=read tS :=
    totalRightSeamTriple_readPair21 F a b n i U UP o q y
  have hW : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fWU (fW.linear x)=read tB :=
    (totalRightSeamTriple_readPair21 F a b n i W WU o q y).trans
      (totalRightSeamTriple_middleReadCast21 F a b vA vB N j r eB o (WU.linear (W.linear q)) y)
  have hInner : tS+tP+tB=0 :=
    LinearMap.congr_fun (nativeKellerMixedInternalRightSeamLeibniz_cross21 F (b₂:=b₂) vA vB m p) q
  have hOrder : tP+tS+tB=0 := (congrArg (fun t => t+tB) (add_comm tP tS)).trans hInner
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b fVU (fV.linear x)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fUP (fU.linear x)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fWU (fW.linear x)=0
  calc
    _ = (read tP+read tS)+read tB := congrArg₂ (fun t s => t+s) (congrArg₂ (fun t s => t+s) hV hU) hW
    _ = read (tP+tS+tB) := (congrArg (fun t => t+read tB) (map_add read _ _).symm).trans (map_add read _ _).symm
    _ = _ := (congrArg read hOrder).trans (map_zero read)

#print axioms nativeKellerMixedBarExteriorTotalRightSeamLeibniz_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
