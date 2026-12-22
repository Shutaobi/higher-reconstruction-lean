import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAMergePhase21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftExtraVertical21

/-! The actual A-unary subroster of TotalD after the left extra.
Its first occurrence is the original inserted-head differential.
The remaining occurrences are the original A unaries, in their
order and multiplicities, extended through the new head and twisted
by exactly minus one relative to the old exterior phase. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalAUnaryFaces21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    List (NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
  (nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix 0).map (fun A =>
    nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F i.inner A))

theorem nativeKellerMixedBarExteriorTotalAUnaryFaces_phase21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    (nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix i.leftDegree).map
      (nativeKellerMixedBarExteriorTotalAFacePhase21 F a b n i) =
    nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b n i := by
  have h := nativeKellerBarSideUnaryFaces_addPhase21 L i.inner.aPrefix i.leftDegree 0
  rw [add_zero] at h
  rw [h,List.map_map]
  exact congrArg (fun f => (nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix 0).map f)
    (funext (nativeKellerMixedBarExteriorTotalAFacePhase_twist21 F a b n i))

private theorem totalLeftAUnary_prependPhase21 {c a₁ : S}
    (v : NativeHochShape31 S c a₁) (j : ℤ) :
    nativeKellerBarSideUnaryFaces21 L (.cons (z:=a) j v) 0 =
    nativeKellerBarSideUnaryHead21 L (z:=a) v 0 j ::
      ((nativeKellerBarSideUnaryFaces21 L v j).map (fun A =>
        nativeKellerBarSideFaceTwist21 L (-1) (nativeKellerBarSideFacePrepend21 L (z:=a) j A))) := by
  have h : 0+(j-1)=(-1)+j := by omega
  rw [nativeKellerBarSideUnaryFaces_cons21 L (z:=a) v 0 j,h,
    nativeKellerBarSideUnaryFaces_addPhase21 L v (-1) j,List.map_map]
  exact congrArg (fun f => nativeKellerBarSideUnaryHead21 L (z:=a) v 0 j ::
    (nativeKellerBarSideUnaryFaces21 L v j).map f)
    (funext (nativeKellerBarSideFacePrepend_twist21 L (z:=a) (-1) j))

theorem nativeKellerMixedBarExteriorTotalLeftInsertedUnary_roster21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b (n-1) iH =
      nativeKellerMixedBarExteriorTotalLeftInsertedUnary21 F a b n i ::
      ((nativeKellerBarSideUnaryFaces21 L i.inner.aPrefix i.leftDegree).map (fun A =>
        nativeKellerMixedBarExteriorTotalAFacePhase21 F a b (n-1) iH
          (nativeKellerBarSideFaceTwist21 L (-1) (nativeKellerBarSideFacePrepend21 L (z:=a) i.leftDegree A)))) := by
  intro iH
  let head := nativeKellerBarSideUnaryHead21 L (z:=a) i.inner.aPrefix 0 i.leftDegree
  let face := nativeKellerMixedBarExteriorTotalAFacePhase21 F a b (n-1) iH
  have hHead : face head=nativeKellerMixedBarExteriorTotalLeftInsertedUnary21 F a b n i :=
    nativeKellerMixedBarExteriorTotalAFacePhase_twist21 F a b (n-1) iH head
  have h := (nativeKellerMixedBarExteriorTotalAUnaryFaces_phase21 F a b (n-1) iH).symm
  refine h.trans ?_
  change (nativeKellerBarSideUnaryFaces21 L (.cons (z:=a) i.leftDegree i.inner.aPrefix) 0).map face = _
  rw [totalLeftAUnary_prependPhase21 (L:=L) a i.inner.aPrefix i.leftDegree,List.map_cons,List.map_map,hHead]

#print axioms nativeKellerMixedBarExteriorTotalAUnaryFaces_phase21
#print axioms nativeKellerMixedBarExteriorTotalLeftInsertedUnary_roster21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
