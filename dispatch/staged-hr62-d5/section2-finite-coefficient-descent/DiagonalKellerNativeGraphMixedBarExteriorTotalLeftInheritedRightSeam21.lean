import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightSeam21

/-! The true P_F/B seam inherits the same right arrow under the
original left extra. Its two literal occurrence lists are empty
when B is nil, and singleton otherwise. The signed singleton
comparison is read in the same original degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftInheritedRightSeam_cons21 {n : ℤ}
    {c a₁ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b
      (⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let insideH := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    (((nativeKellerMixedRightSeamFaces21 F iH.inner).map insideH).map evalAfter).sum+
      (((nativeKellerMixedRightSeamFaces21 F I).map inside).map evalBefore).sum=0 := by
  intro I i iH s inside insideH evalAfter evalBefore
  let I' := iH.inner
  let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,vA,m+p,vB⟩
  let J' := nativeGraphKellerIndexPrepend21 a j J
  let f := inside (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m p)
  let f' := insideH (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) (.cons (z:=a) j vA) vB m p)
  have hBefore : (nativeKellerMixedRightSeamFaces21 F I).map inside=[f] :=
    congrArg (List.map inside) (nativeKellerMixedRightSeamFaces_cons21 F (b₂:=b₂) vA vB m p)
  have hAfter : (nativeKellerMixedRightSeamFaces21 F iH.inner).map insideH=[f'] :=
    congrArg (List.map insideH)
      (nativeKellerMixedRightSeamFaces_cons21 F (b₂:=b₂) (.cons (z:=a) j vA) vB m p)
  have hPair : evalAfter f'+evalBefore f=0 := by
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J' 0 r
    let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let d₀ : NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J j r :=
      nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₂) vA vB j m p r
    let d₁ : NativeKellerMixedBarExteriorCell21 F a b I' 0 r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J' 0 r :=
      nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₂) (.cons (z:=a) j vA) vB 0 m p r
    have h : d₁ (s x)= -(s' (d₀ x)) :=
      LinearMap.congr_fun (nativeKellerMixedBarExteriorRightSeam_extra21 F a b (b₂:=b₂) vA vB j m p r) x
    let y := s' (d₀ x)
    change read (d₁ (s x))+read y=0
    calc
      _ = read (-y)+read y := congrArg (fun z => read z+read y) h
      _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
      _ = _ := neg_add_cancel _
  rw [hAfter,hBefore]
  change (evalAfter f'+0)+(evalBefore f+0)=0
  simpa only [add_zero] using hPair

theorem nativeKellerMixedBarExteriorTotalLeftInheritedRightSeam_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let insideH := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    (((nativeKellerMixedRightSeamFaces21 F iH.inner).map insideH).map evalAfter).sum+
      (((nativeKellerMixedRightSeamFaces21 F i.inner).map inside).map evalBefore).sum=0 := by
  rcases i with ⟨b₀,a₁,⟨c,b₂,vA,m,u⟩,j,r,e⟩
  cases u with
  | nil =>
    change (0 : NativeKellerMixedBarExteriorTotal21 F a b n)+0=0
    exact add_zero 0
  | @cons b₁ b₂ p u =>
    exact totalLeftInheritedRightSeam_cons21 F a b (b₂:=b₂) vA u j m p r e x

#print axioms nativeKellerMixedBarExteriorTotalLeftInheritedRightSeam_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
