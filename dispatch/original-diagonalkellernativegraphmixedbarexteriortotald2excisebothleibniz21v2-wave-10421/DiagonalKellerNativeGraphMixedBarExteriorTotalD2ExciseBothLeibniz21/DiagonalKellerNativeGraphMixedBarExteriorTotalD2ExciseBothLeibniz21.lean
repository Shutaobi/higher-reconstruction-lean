import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2SharedMiddleWindow21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2ExciseBothIncidences21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2ExciseRightLeibniz21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizD2Cross21

/-! Simultaneously remove just the six incident pairs from the actual
ordered D² list, when both sides of its P slot are nonempty.
The shared first-middle row retains its second middle unary.
The left identity is consumed on its actual singleton successor,
without using or assuming the final left-only D² excision. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem bothD2_singleSummedRead21 {X Y Z : Type*} [AddCommMonoid Z]
    (xs : List X) (lift : X → Y) (read : Y → Z) {g : Y} (e : xs.map lift=[g]) :
    (xs.map (fun w => read (lift w))).sum=read g := by
  have hComp : (xs.map lift).map read=xs.map (fun w => read (lift w)) := List.map_map
  have hSingle : (xs.map lift).map read=[read g] := by rw [e,List.map_cons,List.map_nil]
  exact (congrArg List.sum (hComp.symm.trans hSingle)).trans (add_zero (read g))

theorem nativeKellerMixedBarExteriorTotalD2_put_exciseBothLeibniz21
    {n : ℤ} {a₀ a₁ a₂ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m s r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₂,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,.cons (z:=b₂) s vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let B := NativeHochShape31.cons (z:=b₂) s vB
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₂,W,m,B⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let A := nativeKellerSideUnaryLast21 L vA a₀ p 0
    let U := nativeKellerMixedInternalFaceFromA21 F I A
    let H := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA B p m
    let P := nativeKellerMixedInternalFaceMiddleD21 F I
    let G := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) W vB m s
    let V := nativeKellerMixedInternalFaceFromB21 F I
      (nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 W+m) s)
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let fA := lift U
    let fL := lift H
    let fP := lift P
    let fR := lift G
    let fB := lift V
    let gL := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fL.target
      (nativeKellerMixedInternalFaceMiddleD21 F H.target)
    let liftP := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fP.target
    let gPL := liftP (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA B p (m+1))
    let gM := liftP (nativeKellerMixedInternalFaceMiddleD21 F fP.target.inner)
    let gPR := liftP (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) W vB (m+1) s)
    let gR := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fR.target
      (nativeKellerMixedInternalFaceMiddleD21 F G.target)
    let gB := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fB.target
      (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) W vB m (s+1))
    ∃ (gA : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fA.target)
      (pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i))
      (preA postA : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fA.target))
      (preL postL : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fL.target))
      (preP postP : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fP.target))
      (preR postR : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fR.target))
      (preB postB : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fB.target)),
      (nativeKellerMixedLeftSeamFaces21 F fA.target.inner).map
        (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fA.target)=[gA] ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(fA::fL::fP::fR::fB::post) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fA.target=preA++(gA::postA) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fL.target=preL++(gL::postL) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fP.target=preP++(gPL::gM::gPR::postP) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fR.target=preR++(gR::postR) ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fB.target=preB++(gB::postB) ∧
      ∀ x : NativeKellerMixedBarGradedExteriorCell21 F a b n i,
        let term (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
            (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target) :=
          nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x)
        let row (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
          (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map (term f)
        let rest := pre.flatMap row ++ (preA++postA).map (term fA) ++ (preL++postL).map (term fL) ++
          (preP++(gM::postP)).map (term fP) ++ (preR++postR).map (term fR) ++
          (preB++postB).map (term fB) ++ post.flatMap row
        nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
          (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
          rest.sum := by
  intro W B I i A U H P G V lift fA fL fP fR fB gL liftP gPL gM gPR gR gB
  obtain ⟨pre,post,_,hs⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_bothSeamsLeibniz_window21 F a b (a₀:=a₀) (b₂:=b₂)
      vA vB j p m s r e
  obtain ⟨preP,postP,_,hP⟩ :=
    nativeKellerMixedBarExteriorTotalD2_middleSuccessor_bothSeams21 F a b (a₀:=a₀) (b₂:=b₂)
      vA vB j p m s r e
  have hAshape : A.target=nativeHochShapeAppend31 vA (.cons (z:=a₁) (p+1) (.nil a₀)) :=
    nativeKellerSideUnaryLast_target21 L vA a₀ p 0
  let eA : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₂,A.target,m,B⟩ : NativeGraphKellerIndex21 b₀ a₂) j r=n+1 := fA.target.total
  obtain ⟨gA,preA,postA,hSingletonA,_,hA⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_leftSeamSlot_ofAppend21
      F a b vA B A.target j (p+1) m r hAshape eA
  obtain ⟨preL,postL,_,hL⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_middleUnary_order21 F a b (n+1) fL.target
  obtain ⟨_,_,_,_,preR,postR,preB,postB,_,_,_,_,_,_,hR,hB,_⟩ :=
    nativeKellerMixedBarExteriorTotalD2_put_exciseRightLeibniz21 F a b (b₂:=b₂) W vB j m s r e
  let liftA := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fA.target
  let EA := NativeKellerMixedBarGradedExteriorCell21 F a b (n+1) fA.target
  let Z := NativeKellerMixedBarExteriorTotal21 F a b ((n+1)+1)
  let readA : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fA.target → EA →ₗ[k] Z :=
    fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g
  let xsA := nativeKellerMixedLeftSeamFaces21 F fA.target.inner
  let next := (xsA.map (fun z => readA (liftA z))).sum
  have hSA : xsA.map liftA=[gA] := hSingletonA
  have hNext : next=readA gA := bothD2_singleSummedRead21 xsA liftA readA hSA
  let atA (q : EA →ₗ[k] Z) :=
    q.comp fA.linear+(nativeKellerMixedBarExteriorTotalFaceRead21 F a b gL).comp fL.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b gPL).comp fP.linear
  have hLeft : atA next=0 :=
    nativeKellerMixedBarExteriorTotalLeftSeamLeibniz_cross21 F a b (a₀:=a₀) vA B j p m r e
  have hLeft' : atA (readA gA)=0 := (congrArg atA hNext.symm).trans hLeft
  refine ⟨gA,pre,post,preA,postA,preL,postL,preP,postP,preR,postR,preB,postB,hSA,hs,hA,hL,hP,hR,hB,?_⟩
  intro x term row rest
  have zL : term fA gA+term fL gL+term fP gPL=0 := by
    simpa only [atA,readA,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.zero_apply] using
      LinearMap.congr_fun hLeft' x
  have zR : term fP gPR+term fR gR+term fB gB=0 := by
    simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.zero_apply] using
      LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRightSeamLeibniz_cross21
        F a b (b₂:=b₂) W vB j m s r e) x
  calc
    nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      rest.sum+((term fA gA+term fL gL+term fP gPL)+(term fP gPR+term fR gR+term fB gB)) :=
        nativeKellerMixedBarExteriorTotalD2_put_exciseBothIncidences21 F a b n i x
          fA fL fP fR fB gA gL gPL gM gPR gR gB
          pre post preA postA preL postL preP postP preR postR preB postB hs hA hL hP hR hB
    _ = rest.sum + (0 + 0) :=
      congrArg (fun v => rest.sum + v) (congrArg₂ (· + ·) zL zR)
    _ = rest.sum := by simp only [add_zero]

#print axioms nativeKellerMixedBarExteriorTotalD2_put_exciseBothLeibniz21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
