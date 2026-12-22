import HigherReconstruction.DiagonalKellerNativeGraphMixedBarCenterSeamSignedAssoc21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorCenterSeamRead21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! The specific touching two-face square of the literal graded
TotalD: A/P_F then P_F/B, versus P_F/B then A/P_F. The two
final middle-degree expressions are transported in the original
total inclusion. This is one component of D², not the total. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalCenterSeams_cross21 {n : ℤ}
    {a₀ a₁ a₂ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m q r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₂,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,
        .cons (z:=b₂) q vB⟩ : NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let A := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let B := NativeHochShape31.cons (z:=b₂) q vB
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₂,A,m,B⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let fL := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA B p m)
    let fR := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) A vB m q)
    let fLR := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fL.target
      (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB (p+m) q)
    let fRL := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fR.target
      (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p (m+q))
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR).comp fL.linear+
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL).comp fR.linear=0 := by
  intro A B I i fL fR fLR fRL
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT z bT y x
  rcases bT with ⟨g,v⟩
  let H := NativeHochShape31.cons (z:=a₁) p (.nil a₀)
  obtain ⟨u,w,hw⟩ := nativeKellerOriginalTupleAppend_exists21 L vA H aT
  rcases w with ⟨h,unit⟩
  cases unit
  subst aT
  let A₀ := nativeHochPureTensor31 (L:=L) vA u
  let A₁ := nativeHochPureTensor31 (L:=L) A (nativeHochTupleAppend31 vA H u (h,PUnit.unit))
  let B₀ := nativeHochPureTensor31 (L:=M) vB v
  let α := j+nativeHochDeg31 vA
  let β := j+(nativeHochDeg31 A+m)
  let β' := j+(nativeHochDeg31 vA+(p+m))
  let μ := F.push a₀ a₁ p h
  let zL := twist α (-(M.m (a:=b₂) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+m=p+m) μ z))
  let zR := twist β (M.m (a:=b₁) (b:=b₂) (c:=F.obj a₀) (rfl : m+q=m+q) z g)
  let zLR := twist β' (M.m (a:=b₁) (b:=b₂) (c:=F.obj a₁) (rfl : (p+m)+q=(p+m)+q) zL g)
  let c : p+(m+q)=(p+m)+q := (add_assoc p m q).symm
  let zRL₀ := twist α (-(M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+(m+q)=p+(m+q)) μ zR))
  let zRL := twist α (-(M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) c μ zR))
  let fromL := nativeKellerMixedBarExteriorMiddleAt21 F a b fL.target.inner j r o A₀ (g ⊗ₜ[k] B₀) y
  let fromR := nativeKellerMixedBarExteriorMiddleAt21 F a b fR.target.inner j r o A₁ B₀ y
  let finalLR := nativeKellerMixedBarExteriorMiddleAt21 F a b fLR.target.inner j r o A₀ B₀ y
  let finalRL := nativeKellerMixedBarExteriorMiddleAt21 F a b fRL.target.inner j r o A₀ B₀ y
  let readLR := nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) fLR.target.inner j r
  let readRL := nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) fRL.target.inner j r
  let out := readLR.comp finalLR
  have hL : fL.linear x=fromL zL :=
    nativeKellerMixedBarExteriorLeftSeam_pure21 F a b (a₀:=a₀) vA B j p m r o u h z (g ⊗ₜ[k] B₀) y
  have hR : fR.linear x=fromR zR :=
    nativeKellerMixedBarExteriorTotalRightSeam_pure21 F a b A vB j m q r o A₁ z g B₀ y
  have hLR : fLR.linear (fL.linear x)=finalLR zLR :=
    (congrArg fLR.linear hL).trans
      (nativeKellerMixedBarExteriorTotalRightSeam_pure21 F a b vA vB j (p+m) q r o A₀ zL g B₀ y)
  have hRL : fRL.linear (fR.linear x)=finalRL zRL₀ :=
    (congrArg fRL.linear hR).trans
      (nativeKellerMixedBarExteriorLeftSeam_pure21 F a b (a₀:=a₀) vA vB j p (m+q) r o u h zR B₀ y)
  have hReadLR : (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR) (fL.linear x)=out zLR := by
    exact (LinearMap.congr_fun
      (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b ((n+1)+1) fLR.target.inner j r fLR.target.total).symm
      (fLR.linear (fL.linear x))).trans (congrArg readLR hLR)
  have hReadRL₀ : (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL) (fR.linear x)=readRL (finalRL zRL₀) := by
    exact (LinearMap.congr_fun
      (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b ((n+1)+1) fRL.target.inner j r fRL.target.total).symm
      (fRL.linear (fR.linear x))).trans (congrArg readRL hRL)
  have hReadRL : (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL) (fR.linear x)=out zRL :=
    hReadRL₀.trans ((nativeKellerMixedBarExteriorTotalRead_middleCast21 F a b vA vB ((n+1)+1) j r
      c o A₀ B₀ y zRL₀).trans
      (congrArg out (nativeKellerMixedBarExterior_twistNegProductCast21 (M:=M) c α μ zR)))
  have hZ : zLR+zRL=0 :=
    nativeKellerMixedBarCenterSeam_signedAssoc21 F vA j p m q h z g
  change (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR) (fL.linear x)+
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL) (fR.linear x)=0
  calc
    _ = out zLR+out zRL := congrArg₂ (fun x y => x+y) hReadLR hReadRL
    _ = out (zLR+zRL) := (map_add out _ _).symm
    _ = _ := (congrArg out hZ).trans (map_zero out)

#print axioms nativeKellerMixedBarExteriorTotalCenterSeams_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
