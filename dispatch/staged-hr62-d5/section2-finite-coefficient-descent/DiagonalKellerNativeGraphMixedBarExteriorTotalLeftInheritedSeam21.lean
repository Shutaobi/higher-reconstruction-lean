import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeamExtra21

/-! The old nonempty A/P_F seam in the same actual exterior total.
Both literal seam lists have one occurrence, with the same final A
arrow. After the extra the left exterior is degree zero and the
inserted suspended letter changes the prefix phase by minus one.
The nil-old-A augmentation defect is not part of this cancellation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalLeftInheritedSeam_extra21 {n : ℤ}
    {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r) :
    let I : NativeGraphKellerIndex21 b₀ a₂ :=
      ⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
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
    (((nativeKellerMixedLeftSeamFaces21 F iH.inner).map insideH).map evalAfter).sum+
      (((nativeKellerMixedLeftSeamFaces21 F I).map inside).map evalBefore).sum=0 := by
  intro I i iH s inside insideH evalAfter evalBefore
  let I' := nativeGraphKellerIndexPrepend21 a j I
  let J : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₁,b₁,vA,p+m,vB⟩
  let J' := nativeGraphKellerIndexPrepend21 a j J
  let f := inside (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m)
  let f' := insideH (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) (.cons (z:=a) j vA) vB p m)
  have hBefore : (nativeKellerMixedLeftSeamFaces21 F I).map inside=[f] :=
    congrArg (List.map inside) (nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a₀) vA vB p m)
  have hAfter : (nativeKellerMixedLeftSeamFaces21 F iH.inner).map insideH=[f'] :=
    congrArg (List.map insideH)
      (nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a₀) (.cons (z:=a) j vA) vB p m)
  have hPair : evalAfter f'+evalBefore f=0 := by
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J' 0 r
    let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let d₀ : NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J j r :=
      nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) vA vB j p m r
    let d₁ : NativeKellerMixedBarExteriorCell21 F a b I' 0 r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J' 0 r :=
      nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=a₀) (.cons (z:=a) j vA) vB 0 p m r
    have h : d₁ (s x)= -(s' (d₀ x)) := LinearMap.congr_fun
      (nativeKellerMixedBarExteriorLeftSeam_extra21 F a b (a₀:=a₀) vA vB j p m r) x
    let y := s' (d₀ x)
    change read (d₁ (s x))+read y=0
    calc
      _ = read (-y)+read y := congrArg (fun z => read z+read y) h
      _ = -(read y)+read y := congrArg (fun z => z+read y) (map_neg read y)
      _ = _ := neg_add_cancel _
  rw [hAfter,hBefore]
  change (evalAfter f'+0)+(evalBefore f+0)=0
  simpa only [add_zero] using hPair

#print axioms nativeKellerMixedBarExteriorTotalLeftInheritedSeam_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
