import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftNonemptyASector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftInheritedSeam21

/-! The original exterior-left product, A mergers and A/P_F seam
form the horizontal H_L sector. At nil the real seam gives the
projection defect. At an old nonempty prefix it instead cancels
against the inherited seam, and the projection is zero. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
  let am := (nativeKellerBarSideMergeFaces21 L i.inner.aPrefix 0).map
    (fun A => inside (nativeKellerMixedInternalFaceFromA21 F i.inner A))
  (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i ++ am) ++
    (nativeKellerMixedLeftSeamFaces21 F i.inner).map inside

private theorem totalLeftInheritedSeam_of_nonempty21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (h : 0<nativeHochLength31 i.inner.aPrefix)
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
    (((nativeKellerMixedLeftSeamFaces21 F iH.inner).map insideH).map evalAfter).sum+
      (((nativeKellerMixedLeftSeamFaces21 F i.inner).map inside).map evalBefore).sum=0 := by
  rcases i with ⟨b₀,a₁,⟨c,d,vA,m,vB⟩,j,r,e⟩
  have last : NativeHochLastView21 c vA := nativeHochLastView21 vA
  cases last with
  | nil => exact (Nat.not_lt_zero 0 h).elim
  | last v p =>
    exact nativeKellerMixedBarExteriorTotalLeftInheritedSeam_extra21 F a b v vB j p m r e x

theorem nativeKellerMixedBarExteriorTotalLeftHorizontalSector_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    ((nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21 F a b n i).map evalBefore).sum =
      q-nativeKellerMixedBarExteriorTotalLeftProject21 F a b n q := by
  rcases i with ⟨b₀,a₁,⟨c,d,vA,m,vB⟩,j,r,e⟩
  cases vA with
  | nil =>
    intro iH s q evalAfter evalBefore
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    let z := (((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH) ++
      (nativeKellerMixedLeftSeamFaces21 F iH.inner).map inside).map evalAfter).sum
    change z+0=q-nativeKellerMixedBarExteriorTotalLeftProject21 F a b n q
    exact (add_zero z).trans
      (nativeKellerMixedBarExteriorTotalLeftNilHorizontal_extra21 F a b vB j m r e x)
  | @cons a₀ a₂ p v =>
    intro iH s q evalAfter evalBefore
    let J₀ : NativeGraphKellerIndex21 b₀ a₀ := ⟨c,d,v,m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n :=
      ⟨b₀,a₂,nativeGraphKellerIndexPrepend21 a₂ p J₀,j,r,e⟩
    let merge := fun (d : ℤ) (k₀ : NativeKellerMixedBarExteriorIndex21 S T d) =>
      (nativeKellerBarSideMergeFaces21 L k₀.inner.aPrefix 0).map (fun A =>
        nativeKellerMixedBarExteriorTotalInteriorFace21 F a b d k₀
          (nativeKellerMixedInternalFaceFromA21 F k₀.inner A))
    let out₁ := nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH
    let out₀ := nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i
    let u₁ := (((out₁ ++ merge (n-1) iH).map evalAfter).sum)
    let u₀ := (((out₀ ++ merge n i).map evalBefore).sum)
    let v₁ := (((nativeKellerMixedLeftSeamFaces21 F iH.inner).map
      (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH)).map evalAfter).sum
    let v₀ := (((nativeKellerMixedLeftSeamFaces21 F i.inner).map
      (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i)).map evalBefore).sum
    have hu : u₁+u₀=q :=
      nativeKellerMixedBarExteriorTotalLeftNonemptyASector_extra21 F a b J₀ j p r e x
    have hp : 0<nativeHochLength31 i.inner.aPrefix := by
      change 0<nativeHochLength31 v+1
      omega
    have hv : v₁+v₀=0 := totalLeftInheritedSeam_of_nonempty21 F a b n i hp x
    have hProj : nativeKellerMixedBarExteriorTotalLeftProject21 F a b n q=0 :=
      nativeKellerMixedBarExteriorTotalLeftProject_put21 F a b n i x
    have a₁Read : ((nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21 F a b (n-1) iH).map evalAfter).sum=u₁+v₁ := by
      unfold nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21
      rw [List.map_append,List.sum_append]
    have a₀Read : ((nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21 F a b n i).map evalBefore).sum=u₀+v₀ := by
      unfold nativeKellerMixedBarExteriorTotalLeftHorizontalFaces21
      rw [List.map_append,List.sum_append]
    calc
      _ = (u₁+v₁)+(u₀+v₀) := congrArg₂ (fun x y => x+y) a₁Read a₀Read
      _ = (u₁+u₀)+(v₁+v₀) := by ac_rfl
      _ = q+0 := congrArg₂ (fun x y => x+y) hu hv
      _ = _ := by rw [add_zero,hProj,sub_zero]

#print axioms nativeKellerMixedBarExteriorTotalLeftHorizontalSector_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
