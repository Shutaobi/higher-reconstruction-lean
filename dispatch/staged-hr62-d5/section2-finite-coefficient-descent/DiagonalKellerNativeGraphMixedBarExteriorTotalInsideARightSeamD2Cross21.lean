import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedARightSeamDisjoint21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizSuccessor21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! Actual graded Total composition for the opposite A and P_F/B
faces. Both exterior arrows and both exterior degrees are fixed.
Their common output is in exactly the same original degree n+2. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalInsideARightSeam_disjointCross21
    {n : ℤ} {c a₁ : S} {b₀ b₁ b₂ : T}
    {v : NativeHochShape31 S c a₁} (u : NativeHochShape31 T b₀ b₁)
    (A : NativeKellerBarSideFace21 L v) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,v,m,.cons (z:=b₂) p u⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p u⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let U := nativeKellerMixedInternalFaceFromA21 F I A
    let V := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v u m p
    let Rafter := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) A.target u m p
    let Aafter := nativeKellerMixedInternalFaceFromA21 F V.target A
    let fA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fR := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fAR := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fA.target Rafter
    let fRA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fR.target Aafter
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fAR).comp fA.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRA).comp fR.linear=0 := by
  intro I i U V Rafter Aafter fA fR fAR fRA
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o va z vb y x
  let q : NativeGraphKellerCellInput21 F I :=
    nativeHochPureTensor31 (L:=L) I.aPrefix va ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix vb)
  let O := (L.hom a₁ a).X j
  let R := (M.hom b b₀).X r
  let E := NativeGraphKellerCellInput21 F Aafter.target
  let read : E →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b ((n+1)+1) :=
    (nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) Aafter.target j r).comp
      ((TensorProduct.mk k O (E ⊗[k] R) o).comp ((TensorProduct.mk k E R).flip y))
  have hAR : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fAR (fA.linear x) =
      read (Rafter.linear (U.linear q)) :=
    nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i U Rafter o q y
  have hRA : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRA (fR.linear x) =
      read (Aafter.linear (V.linear q)) :=
    nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i V Aafter o q y
  have hz : Rafter.linear (U.linear q)+Aafter.linear (V.linear q)=0 :=
    LinearMap.congr_fun (nativeKellerMixedInternalARightSeam_disjointCross21 F (b₂:=b₂) u A m p) q
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b fAR (fA.linear x)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRA (fR.linear x)=0
  calc
    _ = read (Rafter.linear (U.linear q))+read (Aafter.linear (V.linear q)) :=
      congrArg₂ (fun s t => s+t) hAR hRA
    _ = read (Rafter.linear (U.linear q)+Aafter.linear (V.linear q)) := (map_add read _ _).symm
    _ = 0 := (congrArg read hz).trans (map_zero read)

#print axioms nativeKellerMixedBarExteriorTotalInsideARightSeam_disjointCross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
