import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightInheritedSeam21

/-! The actual P_F/B seam opposite the right extra on old nonempty
B. Both original seam occurrence lists are singletons with the
same first B arrow and the same right appended arrow. The nil
case instead has the right augmentation defect. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalRightInheritedSeam_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (h : 0<nativeHochLength31 i.inner.bSuffix)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let insideH := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    (((nativeKellerMixedRightSeamFaces21 F iH.inner).map insideH).map evalAfter).sum+
      (((nativeKellerMixedRightSeamFaces21 F i.inner).map inside).map evalBefore).sum=0 := by
  rcases i with ⟨b₀,a₁,⟨c,d,vA,m,u⟩,j,r,e⟩
  cases u with
  | nil => exact (Nat.not_lt_zero 0 h).elim
  | @cons b₁ b₂ p u =>
    intro iH s inside insideH evalAfter evalBefore
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,vA,m,.cons (z:=b₂) p u⟩
    let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,vA,m+p,u⟩
    let J' := nativeKellerMixedAppendLastB21 J b r
    let U := nativeHochShapeAppend31 u (.cons (z:=b₀) r (.nil b))
    let f := inside (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA u m p)
    let f' := insideH (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA U m p)
    have hBefore : (nativeKellerMixedRightSeamFaces21 F I).map inside=[f] :=
      congrArg (List.map inside) (nativeKellerMixedRightSeamFaces_cons21 F (b₂:=b₂) vA u m p)
    have hAfter : (nativeKellerMixedRightSeamFaces21 F iH.inner).map insideH=[f'] :=
      congrArg (List.map insideH) (nativeKellerMixedBarExteriorRightInheritedSeam_roster21 F b (b₂:=b₂) vA u m p r)
    have hPair : evalAfter f'+evalBefore f=0 := by
      let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J' j 0
      let y := nativeKellerMixedBarExteriorRightExtra21 F a b J j r (f.linear x)
      have h' : f'.linear (s x)= -y :=
        LinearMap.congr_fun (nativeKellerMixedBarExteriorRightInheritedSeam_extra21 F a b vA u m p j r) x
      change read (f'.linear (s x))+read y=0
      calc
        _ = read (-y)+read y := congrArg (fun z => read z+read y) h'
        _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
        _ = _ := neg_add_cancel _
    rw [hAfter,hBefore]
    change (evalAfter f'+0)+(evalBefore f+0)=0
    simpa only [add_zero] using hPair

#print axioms nativeKellerMixedBarExteriorTotalRightInheritedSeam_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
