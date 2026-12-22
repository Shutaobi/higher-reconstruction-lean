import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightSeamLeibnizWindow21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalMiddleUnaryOccurrence21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2ExciseThree21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightSeamLeibnizD2Cross21

/-! Excise the precise right incident Leibniz triple from the original
nested D² roster. Every other occurrence remains in order, including
the other successors of the first middle unary. Each second position
is measured at its actual target, not in the input list. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem rightD2Excise_secondOfWindow21 {X : Type*} {ls pre post : List X}
    {v h u : X} {c : ℕ} (hc : pre.length=c) (hs : ls=pre++(v::h::u::post)) :
    ∃ ps ts : List X, ps.length=c+1 ∧ ls=ps++(h::ts) := by
  refine ⟨pre++[v],u::post,?_,hs.trans ?_⟩
  · rw [List.length_append,hc,List.length_singleton]
  · rw [List.append_assoc,List.cons_append,List.nil_append]

theorem nativeKellerMixedBarExteriorTotalD2_put_exciseRightLeibniz21
    {n : ℤ} {c a₁ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let H := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m p
    let U := nativeKellerMixedInternalFaceFromB21 F I
      (nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 vA+m) p)
    let fV := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i V
    let fH := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i H
    let fU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let gV := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fV.target
      (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB (m+1) p)
    let gH := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fH.target
      (nativeKellerMixedInternalFaceMiddleD21 F H.target)
    let gU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fU.target
      (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m (p+1))
    let centerOf {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b N z).length+
        2*nativeHochLength31 z.inner.aPrefix+1
    ∃ (pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i))
      (preV postV : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fV.target))
      (preH postH : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fH.target))
      (preU postU : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fU.target)),
      pre.length=centerOf i ∧ preV.length=centerOf fV.target+1 ∧
      preH.length=centerOf fH.target ∧ preU.length=centerOf fU.target+1 ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(fV::fH::fU::post) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fV.target=preV++(gV::postV) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fH.target=preH++(gH::postH) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fU.target=preU++(gU::postU) ∧
      ∀ x : NativeKellerMixedBarGradedExteriorCell21 F a b n i,
        let term (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
            (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target) :=
          nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x)
        let row (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
          (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map (term f)
        let rest := pre.flatMap row ++ (preV++postV).map (term fV) ++
          (preH++postH).map (term fH) ++ (preU++postU).map (term fU) ++ post.flatMap row
        nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
          (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
          rest.sum := by
  intro I i V H U fV fH fU gV gH gU centerOf
  obtain ⟨pre,post,hpre,hfirst⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_rightSeamLeibniz_window21 F a b (b₂:=b₂) vA vB j m p r e
  let eV : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,vA,m+1,.cons (z:=b₂) p vB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n+1 :=
    fV.target.total
  let eU : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,vA,m,.cons (z:=b₂) (p+1) vB⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n+1 :=
    fU.target.total
  have slotV : ∃ ps ts : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fV.target),
      ps.length=centerOf fV.target+1 ∧
        nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fV.target=ps++(gV::ts) := by
    obtain ⟨pv,qv,hpv,hv⟩ :=
      nativeKellerMixedBarExteriorTotalFaces_rightSeamLeibniz_window21 F a b (b₂:=b₂) vA vB j (m+1) p r eV
    have hpv' : pv.length=centerOf fV.target := hpv
    exact rightD2Excise_secondOfWindow21 hpv' hv
  have slotU : ∃ ps ts : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fU.target),
      ps.length=centerOf fU.target+1 ∧
        nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fU.target=ps++(gU::ts) := by
    obtain ⟨pu,qu,hpu,hu⟩ :=
      nativeKellerMixedBarExteriorTotalFaces_rightSeamLeibniz_window21 F a b (b₂:=b₂) vA vB j m (p+1) r eU
    have hpu' : pu.length=centerOf fU.target := hpu
    exact rightD2Excise_secondOfWindow21 hpu' hu
  obtain ⟨pv,qv,hpv,hv⟩ := slotV
  obtain ⟨pu,qu,hpu,hu⟩ := slotU
  obtain ⟨ph,qh,hph,hh⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_middleUnary_order21 F a b (n+1) fH.target
  refine ⟨pre,post,pv,qv,ph,qh,pu,qu,hpre,hpv,hph,hpu,hfirst,hv,hh,hu,?_⟩
  intro x term row rest
  have hz : term fV gV+term fH gH+term fU gU=0 := by
    simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.zero_apply] using
      LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRightSeamLeibniz_cross21
        F a b (b₂:=b₂) vA vB j m p r e) x
  calc
    nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      rest.sum+(term fV gV+term fH gH+term fU gU) :=
        nativeKellerMixedBarExteriorTotalD2_put_exciseThree21 F a b n i x fV fH fU gV gH gU
          pre post pv qv ph qh pu qu hfirst hv hh hu
    _ = rest.sum+0 := congrArg (fun y => rest.sum+y) hz
    _ = rest.sum := add_zero _

#print axioms nativeKellerMixedBarExteriorTotalD2_put_exciseRightLeibniz21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
