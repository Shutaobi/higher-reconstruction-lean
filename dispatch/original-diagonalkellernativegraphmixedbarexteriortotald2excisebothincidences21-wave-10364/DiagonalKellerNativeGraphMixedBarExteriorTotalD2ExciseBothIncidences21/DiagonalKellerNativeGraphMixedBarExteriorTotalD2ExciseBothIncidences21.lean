import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2ExciseThree21

/-! Excision of two disjoint incident triples in the original nested
D² roster. They share the first P-unary row but not a successor.
Only the two flanking occurrences are removed in that row; its
actual centre is retained between the original prefix and suffix.
No vanishing of either triple is assumed in the ordered excision. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem bothIncidenceResidual_add21 {Y : Type*} [AddCommMonoid Y]
    (a m r b q x y z : Y) :
    (a+(m+x))+((r+y)+((b+z)+q))=((((a+m)+r)+b)+q)+(x+y+z) := by
  have hRight : (r+y)+((b+z)+q)=(r+(b+q))+(y+z) :=
    (congrArg (fun t => (r+y)+t) (add_right_comm b z q)).trans (add_add_add_comm r y (b+q) z)
  have hAssoc : (a+m)+(r+(b+q))=(((a+m)+r)+b)+q :=
    (add_assoc (a+m) r (b+q)).symm.trans (add_assoc ((a+m)+r) b q).symm
  calc
    _ = ((a+m)+x)+((r+(b+q))+(y+z)) := congrArg₂ (fun t w => t+w) (add_assoc a m x).symm hRight
    _ = ((a+m)+(r+(b+q)))+(x+(y+z)) := add_add_add_comm (a+m) x (r+(b+q)) (y+z)
    _ = _ := congrArg₂ (fun t w => t+w) hAssoc (add_assoc x y z).symm

theorem nativeKellerMixedBarExteriorTotalD2_put_exciseBothIncidences21
    (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i)
    (fA fL fP fR fB : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (gA : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fA.target)
    (gL : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fL.target)
    (gPL gM gPR : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fP.target)
    (gR : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fR.target)
    (gB : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fB.target)
    (pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i))
    (preA postA : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fA.target))
    (preL postL : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fL.target))
    (preP postP : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fP.target))
    (preR postR : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fR.target))
    (preB postB : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fB.target))
    (hs : nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(fA::fL::fP::fR::fB::post))
    (hA : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fA.target=preA++(gA::postA))
    (hL : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fL.target=preL++(gL::postL))
    (hP : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fP.target=preP++(gPL::gM::gPR::postP))
    (hR : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fR.target=preR++(gR::postR))
    (hB : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fB.target=preB++(gB::postB)) :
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
      rest.sum+((term fA gA+term fL gL+term fP gPL)+(term fP gPR+term fR gR+term fB gB)) := by
  intro term row rest
  let partialRest := pre.flatMap row ++ (preA++postA).map (term fA) ++
    (preL++postL).map (term fL) ++ (preP++(gM::gPR::postP)).map (term fP) ++ (fR::fB::post).flatMap row
  have hOne (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
      (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target)
      (ps ts : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target))
      (h : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target=ps++(g::ts)) :
      (row f).sum=((ps++ts).map (term f)).sum+term f g := by
    change ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map (term f)).sum=_
    simp only [h,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    ac_rfl
  have hMid :
      ((preP++(gM::gPR::postP)).map (term fP)).sum =
        ((preP++(gM::postP)).map (term fP)).sum+term fP gPR := by
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    ac_rfl
  have hPartial : partialRest.sum=rest.sum+(term fP gPR+term fR gR+term fB gB) := by
    simp only [partialRest,rest,List.sum_append,List.flatMap_cons,hMid,hOne fR gR preR postR hR,
      hOne fB gB preB postB hB]
    exact bothIncidenceResidual_add21
      ((pre.flatMap row).sum+((preA++postA).map (term fA)).sum+((preL++postL).map (term fL)).sum)
      ((preP++(gM::postP)).map (term fP)).sum
      ((preR++postR).map (term fR)).sum ((preB++postB).map (term fB)).sum (post.flatMap row).sum
      (term fP gPR) (term fR gR) (term fB gB)
  calc
    nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      partialRest.sum+(term fA gA+term fL gL+term fP gPL) :=
        nativeKellerMixedBarExteriorTotalD2_put_exciseThree21 F a b n i x fA fL fP gA gL gPL
          pre (fR::fB::post) preA postA preL postL preP (gM::gPR::postP) hs hA hL hP
    _ = (rest.sum+(term fP gPR+term fR gR+term fB gB))+(term fA gA+term fL gL+term fP gPL) :=
      congrArg (fun v => v+(term fA gA+term fL gL+term fP gPL)) hPartial
    _ = _ := by ac_rfl

#print axioms nativeKellerMixedBarExteriorTotalD2_put_exciseBothIncidences21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
