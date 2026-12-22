import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2SectorSelector21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFirstAUnaryOccurrence21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftHeadUnaryLeibnizD2Cross21

/-! Discharge the actual same-left unary/product residual by
removing exactly the first A-unary-then-left-product occurrence
from the original inside→left-product selector. The remaining
ordered tail is retained, with all its multiplicities. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalD2LeftUnaryProduct_drop_headA21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,J,j,r,e⟩
    let v := nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x
    let insideTail := (nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i).tail
    let next := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      ((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) f.target).map
        (fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x))).sum
    v .leftProduct .leftUnary+v .leftUnary .leftProduct+v .inside .leftProduct =
      (insideTail.map next).sum := by
  intro J i v insideTail next
  let U := nativeKellerMixedInternalFaceFromA21 F J (nativeKellerBarSideUnaryHead21 L (z:=a₂) I.aPrefix 0 p)
  let fU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
  let fD := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
  let fO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
  let fOD := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) fO.target
  let fDO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I (j+1) p r fD.target.total
  let fUO := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j (p+1) r fU.target.total
  let vOD := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fOD (fO.linear x)
  let vDO := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDO (fD.linear x)
  let vUO := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fUO (fU.linear x)
  let tailValue := (insideTail.map next).sum
  have hO : nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i=[fO] :=
    nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I j p r e
  have hD : nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) fD.target=[fDO] :=
    nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I (j+1) p r fD.target.total
  have hU : nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) fU.target=[fUO] :=
    nativeKellerMixedBarExteriorTotalLeftOuterFaces_prepend21 F a b (a₂:=a₂) I j (p+1) r fU.target.total
  have hI : nativeKellerMixedBarExteriorTotalInteriorFaces21 F a b n i=fU::insideTail :=
    nativeKellerMixedBarExteriorTotalInteriorFaces_firstAUnary21 F a b (a₂:=a₂) I j p r e
  have hOD : v .leftProduct .leftUnary=vOD := by
    let per := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b
        (nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) f.target) (f.linear x)+0
    change ((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).map per).sum=vOD
    exact (congrArg (fun fs => (fs.map per).sum) hO).trans ((add_zero (vOD+0)).trans (add_zero vOD))
  have hDO₀ : next fD=vDO :=
    (congrArg (fun fs => (fs.map (fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (fD.linear x))).sum)
      hD).trans (add_zero vDO)
  have hDO : v .leftUnary .leftProduct=vDO :=
    (add_zero (next fD)).trans hDO₀
  have hUO : next fU=vUO :=
    (congrArg (fun fs => (fs.map (fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (fU.linear x))).sum)
      hU).trans (add_zero vUO)
  have hIn : v .inside .leftProduct=vUO+tailValue :=
    (congrArg (fun fs => (fs.map next).sum) hI).trans (congrArg (fun z => z+tailValue) hUO)
  have h : vOD+vDO+vUO=0 :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalLeftHeadUnaryLeibniz_cross21 F a b (a₂:=a₂) I j p r e) x
  calc
    _ = (vOD+vDO)+(vUO+tailValue) := congrArg₂ (fun x y => x+y) (congrArg₂ (fun x y => x+y) hOD hDO) hIn
    _ = ((vOD+vDO)+vUO)+tailValue := (add_assoc _ _ _).symm
    _ = 0+tailValue := congrArg (fun z => z+tailValue) h
    _ = _ := zero_add _

#print axioms nativeKellerMixedBarExteriorTotalD2LeftUnaryProduct_drop_headA21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
