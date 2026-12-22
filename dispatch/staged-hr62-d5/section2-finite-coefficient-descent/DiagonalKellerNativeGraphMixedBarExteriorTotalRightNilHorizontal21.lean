import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalUnilateralProject21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightNilSector21

/-! The actual nil-old-B horizontal sector after the signed right
extra. The new P_F/B seam precedes the exterior-right product
in TotalD. The two actual faces give the original right defect,
including its degree transport across r+0=r. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalRightInsertedOuter21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarExteriorTotalFace21 F a b (n-1)
      (nativeKellerMixedBarExteriorRightExtraIndex21 b i) :=
  nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b i.inner b i.leftDegree i.rightDegree 0
    (nativeKellerMixedBarExteriorRightExtraIndex21 b i).total

theorem nativeKellerMixedBarExteriorTotalRightInsertedOuter_roster21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1)
        (nativeKellerMixedBarExteriorRightExtraIndex21 b i) =
      [nativeKellerMixedBarExteriorTotalRightInsertedOuter21 F a b n i] :=
  nativeKellerMixedBarExteriorTotalRightOuterFaces_append21 F a b i.inner
    b i.leftDegree i.rightDegree 0 (nativeKellerMixedBarExteriorRightExtraIndex21 b i).total

private theorem totalRightInsertedOuter_read21 {b₁ : T} {a₁ : S}
    (n : ℤ) (I : NativeGraphKellerIndex21 b₁ a₁) (j r : ℤ)
    {q : ℤ} (hq : q=r) (h : r+0=q)
    (x : NativeKellerMixedBarExteriorCell21 F a b I j r) :
    nativeKellerMixedBarExteriorTotalRead21 F a b n I j q
      (nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b j h
        (nativeKellerMixedBarExteriorRightExtra21 F a b I j r x)) =
    nativeKellerMixedBarExteriorTotalRead21 F a b n I j r x := by
  subst q
  exact congrArg (nativeKellerMixedBarExteriorTotalRead21 F a b n I j r)
    (LinearMap.congr_fun (nativeKellerMixedBarExteriorRightOuter_extra21 F a b I j r) x)

theorem nativeKellerMixedBarExteriorTotalRightInsertedOuter_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let f := nativeKellerMixedBarExteriorTotalRightInsertedOuter21 F a b n i
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b i.inner i.leftDegree i.rightDegree
    nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x)) =
      nativeKellerMixedBarExteriorTotalPut21 F a b n i x := by
  intro f s
  let j := i.leftDegree
  let r := i.rightDegree
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b n i
  have hRead : nativeKellerMixedBarExteriorTotalRead21 F a b n i.inner j r x=put x :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b n i.inner j r i.total) x
  change nativeKellerMixedBarExteriorTotalRead21 F a b n i.inner j (r+0)
      (nativeKellerMixedBarExteriorRightSignedOuter21 F a b i.inner b j (rfl : r+0=r+0) (s x))=put x
  exact (totalRightInsertedOuter_read21 F a b n i.inner j r (add_zero r) rfl x).trans hRead

theorem nativeKellerMixedBarExteriorTotalRightNilHorizontal_extra21 {n : ℤ}
    {c a₁ : S} {b₁ : T} (vA : NativeHochShape31 S c a₁) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r) :
    let I : NativeGraphKellerIndex21 b₁ a₁ := ⟨c,b₁,vA,m,.nil b₁⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₁,a₁,I,j,r,e⟩
    let iH := nativeKellerMixedBarExteriorRightExtraIndex21 b i
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b I j r
    let eval := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
    ((((nativeKellerMixedRightSeamFaces21 F iH.inner).map inside) ++
      nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH).map eval).sum =
      q-nativeKellerMixedBarExteriorTotalRightProject21 F a b n q := by
  intro I i iH inside s eval q
  let fO := nativeKellerMixedBarExteriorTotalRightInsertedOuter21 F a b n i
  let fS := inside (nativeKellerMixedRightSeamFace21 F (b₂:=b₁) vA (.nil b) m r)
  let target := nativeKellerMixedBarExteriorTotalRightNilTarget21 b vA j m r e
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n target.inner j 0
  let keep := nativeKellerMixedBarExteriorTotalPut21 F a b n i
  let dO := nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b j (add_zero r)
  let dS := nativeKellerMixedBarExteriorRightSeam21 F a b (b₂:=b₁) vA (.nil b) j m r 0
  let y := nativeKellerMixedBarExteriorRightNilSection21 F a b vA j (m+r)
    (nativeKellerMixedBarExteriorRightNilAug21 F a b (b₁:=b₁) vA j (rfl : m+r=m+r) x)
  let proj := nativeKellerMixedBarExteriorTotalRightProject21 F a b n
  have hOut : nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH=[fO] :=
    nativeKellerMixedBarExteriorTotalRightInsertedOuter_roster21 F a b n i
  have hSeam : (nativeKellerMixedRightSeamFaces21 F iH.inner).map inside=[fS] :=
    congrArg (List.map inside) (nativeKellerMixedRightSeamFaces_cons21 F (b₂:=b₁) vA (.nil b) m r)
  have hO : eval fO=keep (dO (s x)) :=
    (nativeKellerMixedBarExteriorTotalRightInsertedOuter_extra21 F a b n i x).trans
      (congrArg keep (LinearMap.congr_fun (nativeKellerMixedBarExteriorRightOuter_extra21 F a b I j r) x)).symm
  have hS : eval fS=read (dS (s x)) := rfl
  have hProj : read y=proj q := by
    have h : read = nativeKellerMixedBarExteriorTotalPut21 F a b n target :=
      nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b n target.inner j 0 target.total
    exact (LinearMap.congr_fun h y).trans
      (nativeKellerMixedBarExteriorTotalRightProject_nil21 F a b vA j m r e x).symm
  have hDefect : keep (dO (s x))+read (dS (s x))=q-read y :=
    nativeKellerMixedBarExteriorRightNilSector_defect21 F a b vA j m r keep read x
  rw [hSeam,hOut]
  change eval fS+(eval fO+0)=q-proj q
  rw [add_zero]
  calc
    _ = read (dS (s x))+keep (dO (s x)) := congrArg₂ (fun x y => x+y) hS hO
    _ = keep (dO (s x))+read (dS (s x)) := add_comm _ _
    _ = q-read y := hDefect
    _ = _ := congrArg (fun z => q-z) hProj

#print axioms nativeKellerMixedBarExteriorTotalRightInsertedOuter_roster21
#print axioms nativeKellerMixedBarExteriorTotalRightInsertedOuter_extra21
#print axioms nativeKellerMixedBarExteriorTotalRightNilHorizontal_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
