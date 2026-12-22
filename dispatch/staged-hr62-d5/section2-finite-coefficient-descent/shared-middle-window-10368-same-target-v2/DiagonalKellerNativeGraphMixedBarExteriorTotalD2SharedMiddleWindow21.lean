import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalBothSeamsLeibnizWindow21

/-! In the single actual successor row after the first middle unary,
the two distinct graph-action occurrences flank its unchanged second
middle unary. No computation of a cancellation is used here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalD2_middleSuccessor_bothSeams21
    {n : ℤ} {a₀ a₁ a₂ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m s r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₂,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,.cons (z:=b₂) s vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let B := NativeHochShape31.cons (z:=b₂) s vB
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₂,W,m,B⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let fP := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedInternalFaceMiddleD21 F I)
    let liftP := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fP.target
    let gL := liftP (nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA B p (m+1))
    let gM := liftP (nativeKellerMixedInternalFaceMiddleD21 F fP.target.inner)
    let gR := liftP (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) W vB (m+1) s)
    ∃ pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fP.target),
      pre.length=(nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) fP.target).length+
        2*(nativeHochLength31 fP.target.inner.aPrefix-1)+2 ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fP.target=pre++(gL::gM::gR::post) := by
  intro W B I i fP liftP gL gM gR
  let J : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₂,W,m+1,B⟩
  let eP : nativeKellerMixedBarExteriorDegree21 J j r=n+1 := fP.target.total
  let U := nativeKellerMixedInternalFaceFromA21 F J (nativeKellerSideUnaryLast21 L vA a₀ p 0)
  let V := nativeKellerMixedInternalFaceFromB21 F J
    (nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 W+(m+1)) s)
  obtain ⟨pre,post,hp,ho⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_bothSeamsLeibniz_window21 F a b (a₀:=a₀) (b₂:=b₂)
      vA vB j p (m+1) s r eP
  let q := (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b (n+1) fP.target).length+
    2*(nativeHochLength31 fP.target.inner.aPrefix-1)
  let pre₀ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fP.target) := pre
  let post₀ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) fP.target) := post
  have hp' : pre₀.length=q+1 := hp
  refine ⟨List.append pre₀ [liftP U],liftP V::post₀,?_,?_⟩
  · calc
      _ = pre₀.length+1 := by rw [List.length_append,List.length_singleton]
      _ = (q+1)+1 := congrArg (fun z : ℕ => z+1) hp'
      _ = _ := Nat.add_assoc q 1 1
  · have h : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fP.target =
        List.append pre₀ (liftP U::gL::gM::gR::liftP V::post₀) := ho
    exact h.trans (by simp only [List.append_assoc,List.cons_append,List.nil_append])

#print axioms nativeKellerMixedBarExteriorTotalD2_middleSuccessor_bothSeams21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
