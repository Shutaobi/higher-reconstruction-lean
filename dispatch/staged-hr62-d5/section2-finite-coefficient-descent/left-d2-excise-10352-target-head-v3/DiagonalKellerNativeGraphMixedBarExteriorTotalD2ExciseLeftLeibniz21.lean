import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizWindow21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalMiddleUnaryOccurrence21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2ExciseThree21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizD2Cross21

/-! Remove the literal last-A, left seam and middle unary incident
pairs from the original D² roster, with all other occurrences retained.
The last-A successor is taken from its actual dependent cell, and
the strict summed left Leibniz identity is used via that singleton. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem leftD2Excise_singleMapSum21 {X Y Z : Type*} [AddCommMonoid Z]
    (ls : List X) (lift : X → Y) (read : Y → Z) {g : Y} (h : ls.map lift=[g]) :
    (ls.map (fun v => read (lift v))).sum=read g := by
  have hComp : (ls.map lift).map read=ls.map (fun v => read (lift v)) := List.map_map
  have hh : (ls.map lift).map read=[read g] := by rw [h,List.map_cons,List.map_nil]
  exact (congrArg List.sum (hComp.symm.trans hh)).trans (add_zero (read g))

theorem nativeKellerMixedBarExteriorTotalD2_put_exciseLeftLeibniz21
    {n : ℤ} {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,W,m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let A := nativeKellerSideUnaryLast21 L vA a₀ p 0
    let U := nativeKellerMixedInternalFaceFromA21 F I A
    let H := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let fU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fH := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i H
    let fV := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let gH := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fH.target
      (nativeKellerMixedInternalFaceMiddleD21 F H.target)
    let gV := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fV.target
      (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p (m+1))
    let leftStart {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b N z).length+
        2*(nativeHochLength31 z.inner.aPrefix-1)+1
    let leftSlot {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b N z).length+
        2*(nativeHochLength31 z.inner.aPrefix-1)+2
    let centerOf {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b N z).length+
        2*nativeHochLength31 z.inner.aPrefix+1
    ∃ (gU : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fU.target)
      (pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i))
      (preU postU : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fU.target))
      (preH postH : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fH.target))
      (preV postV : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fV.target)),
      (nativeKellerMixedLeftSeamFaces21 F fU.target.inner).map
        (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fU.target)=[gU] ∧
      pre.length=leftStart i ∧ preU.length=leftSlot fU.target ∧
      preH.length=centerOf fH.target ∧ preV.length=leftSlot fV.target ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(fU::fH::fV::post) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fU.target=preU++(gU::postU) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fH.target=preH++(gH::postH) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fV.target=preV++(gV::postV) ∧
      ∀ x : NativeKellerMixedBarGradedExteriorCell21 F a b n i,
        let term (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
            (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target) :=
          nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x)
        let row (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
          (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map (term f)
        let rest := pre.flatMap row ++ (preU++postU).map (term fU) ++
          (preH++postH).map (term fH) ++ (preV++postV).map (term fV) ++ post.flatMap row
        nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
          (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
          rest.sum := by
  intro W I i A U H V fU fH fV gH gV leftStart leftSlot centerOf
  obtain ⟨pre,post,hpre,hfirst⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_leftSeamLeibniz_window21 F a b (a₀:=a₀) vA vB j p m r e
  have hA : A.target=nativeHochShapeAppend31 vA (.cons (z:=a₁) (p+1) (.nil a₀)) :=
    nativeKellerSideUnaryLast_target21 L vA a₀ p 0
  let eU : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,A.target,m,vB⟩ : NativeGraphKellerIndex21 b₀ a₂) j r=n+1 :=
    fU.target.total
  obtain ⟨gU,pu,qu,hsu,hpu,hu⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_leftSeamSlot_ofAppend21
      F a b vA vB A.target j (p+1) m r hA eU
  let eV : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,W,m+1,vB⟩ : NativeGraphKellerIndex21 b₀ a₂) j r=n+1 :=
    fV.target.total
  obtain ⟨gV',pv,qv,hsv',hpv,hv'⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_leftSeamSlot_ofAppend21 F a b vA vB W j p (m+1) r rfl eV
  let liftV := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fV.target
  have hRawV : nativeKellerMixedLeftSeamFaces21 F fV.target.inner =
      [nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p (m+1)] :=
    nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a₀) vA vB p (m+1)
  have hCanonicalV : (nativeKellerMixedLeftSeamFaces21 F fV.target.inner).map liftV=[gV] := by
    simpa only [List.map_cons,List.map_nil] using congrArg (List.map liftV) hRawV
  let gV₀ : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fV.target := gV'
  have hSelectedV : (nativeKellerMixedLeftSeamFaces21 F fV.target.inner).map liftV=[gV₀] := hsv'
  have hgV : gV₀=gV := (List.cons.inj (hSelectedV.symm.trans hCanonicalV)).1
  let pv₀ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fV.target) := pv
  let qv₀ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fV.target) := qv
  have hv₀ : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fV.target=
      List.append pv₀ (List.cons gV₀ qv₀) := hv'
  have hv : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fV.target=pv₀++(gV::qv₀) :=
    hv₀.trans (congrArg (fun (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fV.target) =>
      List.append pv₀ (List.cons g qv₀)) hgV)
  obtain ⟨ph,qh,hph,hh⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_middleUnary_order21 F a b (n+1) fH.target
  let liftU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fU.target
  let EU := NativeKellerMixedBarGradedExteriorCell21 F a b (n+1) fU.target
  let Z := NativeKellerMixedBarExteriorTotal21 F a b ((n+1)+1)
  let readU : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fU.target → EU →ₗ[k] Z :=
    fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g
  let lsU := nativeKellerMixedLeftSeamFaces21 F fU.target.inner
  let next := (lsU.map (fun z => readU (liftU z))).sum
  have hSelectedU : lsU.map liftU=[gU] := hsu
  have hNext : next=readU gU := leftD2Excise_singleMapSum21 lsU liftU readU hSelectedU
  let atU (P : EU →ₗ[k] Z) :=
    P.comp fU.linear+(nativeKellerMixedBarExteriorTotalFaceRead21 F a b gH).comp fH.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b gV).comp fV.linear
  have hAll : atU next=0 :=
    nativeKellerMixedBarExteriorTotalLeftSeamLeibniz_cross21 F a b (a₀:=a₀) vA vB j p m r e
  have hSingle : atU (readU gU)=0 := (congrArg atU hNext.symm).trans hAll
  refine ⟨gU,pre,post,pu,qu,ph,qh,pv₀,qv₀,hSelectedU,hpre,hpu,hph,hpv,hfirst,hu,hh,hv,?_⟩
  intro x term row rest
  have hz : term fU gU+term fH gH+term fV gV=0 := by
    simpa only [atU,readU,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.zero_apply] using
      LinearMap.congr_fun hSingle x
  calc
    nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      rest.sum+(term fU gU+term fH gH+term fV gV) :=
        nativeKellerMixedBarExteriorTotalD2_put_exciseThree21 F a b n i x fU fH fV gU gH gV
          pre post pu qu ph qh pv₀ qv₀ hfirst hu hh hv
    _ = rest.sum+0 := congrArg (fun y => rest.sum+y) hz
    _ = rest.sum := add_zero _

#print axioms nativeKellerMixedBarExteriorTotalD2_put_exciseLeftLeibniz21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
