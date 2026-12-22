import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalUnilateralProject21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftNilDefect21

/-! The actual new left exterior face and the A/P_F seam after the
original left degeneracy. They are read in the common original grade
by the existing direct-sum placement. For a nil old A prefix there
are no old left exterior or seam terms, and the new two faces sum to
the actual unilateral defect. The right side is unrestricted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalLeftInsertedOuter21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarExteriorTotalFace21 F a b (n-1)
      (nativeKellerMixedBarExteriorLeftExtraIndex21 a i) :=
  nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a) i.inner 0 i.leftDegree i.rightDegree
    (nativeKellerMixedBarExteriorLeftExtraIndex21 a i).total

theorem nativeKellerMixedBarExteriorTotalLeftInsertedOuter_roster21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1)
        (nativeKellerMixedBarExteriorLeftExtraIndex21 a i) =
      [nativeKellerMixedBarExteriorTotalLeftInsertedOuter21 F a b n i] :=
  nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a) i.inner
    0 i.leftDegree i.rightDegree (nativeKellerMixedBarExteriorLeftExtraIndex21 a i).total

private theorem totalLeftInsertedOuter_read21 {b₀ : T} {a₁ : S}
    (n : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ)
    {q : ℤ} (hq : q=j) (h : 0+j=q)
    (x : NativeKellerMixedBarExteriorCell21 F a b I j r) :
    nativeKellerMixedBarExteriorTotalRead21 F a b n I q r
      (nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a) I r h
        (nativeKellerMixedBarExteriorLeftExtra21 F a b I j r x)) =
    nativeKellerMixedBarExteriorTotalRead21 F a b n I j r x := by
  subst q
  have he : nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a) I r h
      (nativeKellerMixedBarExteriorLeftExtra21 F a b I j r x)=x := by
    change (twist 0 (nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a) I r (zero_add j)))
      (nativeKellerMixedBarExteriorLeftExtra21 F a b I j r x)=x
    simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
    exact LinearMap.congr_fun (nativeKellerMixedBarExteriorLeftOuter_extra21 F a b I j r) x
  exact congrArg (nativeKellerMixedBarExteriorTotalRead21 F a b n I j r) he

theorem nativeKellerMixedBarExteriorTotalLeftInsertedOuter_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let f := nativeKellerMixedBarExteriorTotalLeftInsertedOuter21 F a b n i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x)) =
      nativeKellerMixedBarExteriorTotalPut21 F a b n i x := by
  intro f s
  let j := i.leftDegree
  let r := i.rightDegree
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b n i
  have hRead : nativeKellerMixedBarExteriorTotalRead21 F a b n i.inner j r x=put x :=
    LinearMap.congr_fun
      (nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b n i.inner j r i.total) x
  change nativeKellerMixedBarExteriorTotalRead21 F a b n i.inner (0+j) r
      (nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a) i.inner r (rfl : 0+j=0+j) (s x)) = put x
  exact (totalLeftInsertedOuter_read21 F a b n i.inner j r (zero_add j) rfl x).trans hRead

theorem nativeKellerMixedBarExteriorTotalLeftNilHorizontal_extra21 {n : ℤ}
    {c : S} {b₀ b₁ : T} (vB : NativeHochShape31 T b₀ b₁) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r) :
    let I : NativeGraphKellerIndex21 b₀ c := ⟨c,b₁,.nil c,m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,c,I,j,r,e⟩
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n-1) iH
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let eval := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let q := nativeKellerMixedBarExteriorTotalPut21 F a b n i x
    (((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH) ++
      (nativeKellerMixedLeftSeamFaces21 F iH.inner).map inside).map eval).sum =
      q - nativeKellerMixedBarExteriorTotalLeftProject21 F a b n q := by
  intro I i iH inside s eval q
  let fO := nativeKellerMixedBarExteriorTotalLeftInsertedOuter21 F a b n i
  let fS := inside (nativeKellerMixedLeftSeamFace21 F (a₀:=c) (.nil a) vB j m)
  let target := nativeKellerMixedBarExteriorTotalLeftNilTarget21 a vB j m r e
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b n target.inner 0 r
  let y := nativeKellerMixedBarExteriorLeftNilSection21 F a b vB (j+m) r
    (nativeKellerMixedBarExteriorLeftNilAug21 F a b (c:=c) vB r (rfl : j+m=j+m) x)
  let proj := nativeKellerMixedBarExteriorTotalLeftProject21 F a b n
  have hOut : nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n-1) iH=[fO] :=
    nativeKellerMixedBarExteriorTotalLeftInsertedOuter_roster21 F a b n i
  have hSeam : (nativeKellerMixedLeftSeamFaces21 F iH.inner).map inside=[fS] := by
    have h := (nativeKellerMixedBarExteriorLeftNilSeam_roster21 F a (c:=c) vB j m).2
    exact congrArg (List.map inside) h
  have hO : eval fO=q := nativeKellerMixedBarExteriorTotalLeftInsertedOuter_extra21 F a b n i x
  have hProj : read y=proj q := by
    have beta : read = nativeKellerMixedBarExteriorTotalPut21 F a b n target :=
      nativeKellerMixedBarExteriorTotalRead_ofDegree21 F a b n target.inner 0 r target.total
    exact (LinearMap.congr_fun beta y).trans
      (nativeKellerMixedBarExteriorTotalLeftProject_nil21 F a b vB j m r e x).symm
  have hS : eval fS= -(proj q) := by
    let d := nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=c) (.nil a) vB 0 j m r
    change read (d (s x))= -(proj q)
    have hs : d (s x)= -y := LinearMap.congr_fun
      (nativeKellerMixedBarExteriorLeftNilSeam_extra21 F a b (c:=c) vB j m r) x
    calc
      _ = read (-y) := congrArg read hs
      _ = -(read y) := map_neg read y
      _ = _ := congrArg Neg.neg hProj
  rw [hOut,hSeam]
  change eval fO+(eval fS+0)=q-proj q
  rw [add_zero]
  calc
    _ = q+ -(proj q) := congrArg₂ (fun x y => x+y) hO hS
    _ = _ := (sub_eq_add_neg _ _).symm

#print axioms nativeKellerMixedBarExteriorTotalLeftInsertedOuter_roster21
#print axioms nativeKellerMixedBarExteriorTotalLeftInsertedOuter_extra21
#print axioms nativeKellerMixedBarExteriorTotalLeftNilHorizontal_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
