import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightNonemptyBSector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightInheritedSeam21

/-! The original right horizontal H_R sector, in its actual order:
P_F/B seam, B mergers, then the exterior-right product. The nil
case gives the right projection defect; the original last-B view
and inherited first seam handle every nonempty B prefix. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalRightHorizontalFaces21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  ((nativeKellerMixedRightSeamFaces21 F i.inner).map
      (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i)) ++
    (nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b n i ++
      nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i)

private theorem totalRightHorizontal_snoc_pos21 {b₀ b₁ b₂ : T}
    (u : NativeHochShape31 T b₁ b₂) (p : ℤ) :
    0<nativeHochLength31 (nativeHochShapeAppend31 u (.cons (z:=b₁) p (.nil b₀))) := by
  cases u with
  | nil => decide
  | cons q u =>
    change 0<nativeHochLength31 (nativeHochShapeAppend31 u (.cons (z:=b₁) p (.nil b₀)))+1
    omega

private theorem totalRightHorizontal_projection_zero21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (h : 0<nativeHochLength31 i.inner.bSuffix)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalRightProject21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)=0 := by
  rw [nativeKellerMixedBarExteriorTotalRightProject_put21]
  rcases i with ⟨b₀,a₁,⟨c,d,v,m,u⟩,j,r,e⟩
  cases u with
  | nil => exact (Nat.not_lt_zero 0 h).elim
  | cons p u => rfl

theorem nativeKellerMixedBarExteriorTotalRightHorizontalSector_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorRightExtraIndex21 b K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorRightExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    ((nativeKellerMixedBarExteriorTotalRightHorizontalFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalRightHorizontalFaces21 F a b n i).map evalBefore).sum =
      q-nativeKellerMixedBarExteriorTotalRightProject21 F a b n q := by
  rcases i with ⟨b₀,a₁,⟨c,d,vA,m,u⟩,j,r,e⟩
  have last : NativeHochLastView21 b₀ u := nativeHochLastView21 u
  cases last with
  | nil =>
    intro iH s q evalAfter evalBefore
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    let z := ((((nativeKellerMixedRightSeamFaces21 F iH.inner).map inside) ++
      nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH).map evalAfter).sum
    change z+0=q-nativeKellerMixedBarExteriorTotalRightProject21 F a b n q
    exact (add_zero z).trans
      (nativeKellerMixedBarExteriorTotalRightNilHorizontal_extra21 F a b vA j m r e x)
  | last u p =>
    intro iH s q evalAfter evalBefore
    let I : NativeGraphKellerIndex21 _ a₁ := ⟨c,_,vA,m,u⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n :=
      ⟨b₀,a₁,nativeKellerMixedAppendLastB21 I b₀ p,j,r,e⟩
    let u₁ := ((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b (n-1) iH ++
      nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH).map evalAfter).sum
    let u₀ := ((nativeKellerMixedBarExteriorTotalBMergeFaces21 F a b n i ++
      nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i).map evalBefore).sum
    let v₁ := (((nativeKellerMixedRightSeamFaces21 F iH.inner).map
      (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH)).map evalAfter).sum
    let v₀ := (((nativeKellerMixedRightSeamFaces21 F i.inner).map
      (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i)).map evalBefore).sum
    have hp : 0<nativeHochLength31 i.inner.bSuffix := totalRightHorizontal_snoc_pos21 (b₀:=b₀) u p
    have hu : u₁+u₀=q := nativeKellerMixedBarExteriorTotalRightNonemptyBSector_extra21 F a b I b₀ j p r e x
    have hv : v₁+v₀=0 := nativeKellerMixedBarExteriorTotalRightInheritedSeam_extra21 F a b n i hp x
    have hProj : nativeKellerMixedBarExteriorTotalRightProject21 F a b n q=0 :=
      totalRightHorizontal_projection_zero21 F a b n i hp x
    have h₁Read : ((nativeKellerMixedBarExteriorTotalRightHorizontalFaces21 F a b (n-1) iH).map evalAfter).sum=v₁+u₁ := by
      unfold nativeKellerMixedBarExteriorTotalRightHorizontalFaces21
      rw [List.map_append,List.sum_append]
    have h₀Read : ((nativeKellerMixedBarExteriorTotalRightHorizontalFaces21 F a b n i).map evalBefore).sum=v₀+u₀ := by
      unfold nativeKellerMixedBarExteriorTotalRightHorizontalFaces21
      rw [List.map_append,List.sum_append]
    calc
      _ = (v₁+u₁)+(v₀+u₀) := congrArg₂ (fun x y => x+y) h₁Read h₀Read
      _ = (v₁+v₀)+(u₁+u₀) := by ac_rfl
      _ = 0+q := congrArg₂ (fun x y => x+y) hv hu
      _ = _ := by rw [zero_add,hProj,sub_zero]

#print axioms nativeKellerMixedBarExteriorTotalRightHorizontalSector_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
