import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizWindow21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightSeamLeibnizWindow21

/-! The five consecutive original first faces when both sides of P
are nonempty. The two strict windows intersect at their literal
middle position, not by comparing the values of any face maps. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem bothSeamWindow_splice21 {X : Type*} {fs pl ql pr qr : List X}
    {u h v g w : X} (hl : fs=pl++(u::h::v::ql)) (hr : fs=pr++(v::g::w::qr))
    (hd : (pl++[u,h]).length=pr.length) : fs=pl++(u::h::v::g::w::qr) := by
  have hl' : fs=(pl++[u,h])++(v::ql) := hl.trans (by
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  have ht : v::ql=v::g::w::qr := List.append_inj_right (hl'.symm.trans hr) hd
  exact hl.trans (congrArg (fun xs => pl++(u::h::v::xs)) (List.cons.inj ht).2)

private theorem bothSeamWindow_Apos21 {a₀ a₁ a₂ : S}
    (vA : NativeHochShape31 S a₁ a₂) (p : ℤ) :
    0<nativeHochLength31 (nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))) := by
  cases vA <;> exact Nat.succ_pos _

private theorem bothSeamWindow_rank21 (l c : ℕ) (hc : 0<c) :
    (l+2*(c-1)+1)+2=l+2*c+1 := by omega

theorem nativeKellerMixedBarExteriorTotalFaces_bothSeamsLeibniz_window21
    {n : ℤ} {a₀ a₁ a₂ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m s r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₂,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,.cons (z:=b₂) s vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let B := NativeHochShape31.cons (z:=b₂) s vB
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₂,W,m,B⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let lift := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    let U := nativeKellerMixedInternalFaceFromA21 F I (nativeKellerSideUnaryLast21 L vA a₀ p 0)
    let H := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA B p m
    let P := nativeKellerMixedInternalFaceMiddleD21 F I
    let G := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) W vB m s
    let V := nativeKellerMixedInternalFaceFromB21 F I
      (nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 W+m) s)
    ∃ pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i),
      pre.length=(nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).length+
        2*(nativeHochLength31 I.aPrefix-1)+1 ∧
      nativeKellerMixedBarExteriorTotalFaces21 F a b n i=
        pre++(lift U::lift H::lift P::lift G::lift V::post) := by
  intro W B I i lift U H P G V
  obtain ⟨pl,ql,hpl,hl⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_leftSeamLeibniz_window21 F a b (a₀:=a₀) vA B j p m r e
  obtain ⟨pr,qr,hpr,hr⟩ :=
    nativeKellerMixedBarExteriorTotalFaces_rightSeamLeibniz_window21 F a b (b₂:=b₂) W vB j m s r e
  let l := (nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).length
  let kA := nativeHochLength31 I.aPrefix
  have hkA : 0<kA := bothSeamWindow_Apos21 (a₀:=a₀) vA p
  have hL : pl.length=l+2*(kA-1)+1 := hpl
  have hR : pr.length=l+2*kA+1 := hpr
  have hd : (pl++[lift U,lift H]).length=pr.length := by
    have hn : ([lift U,lift H] : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i)).length=2 := rfl
    calc
      _ = pl.length+2 := by rw [List.length_append,hn]
      _ = (l+2*(kA-1)+1)+2 := congrArg (fun c : ℕ => c+2) hL
      _ = l+2*kA+1 := bothSeamWindow_rank21 l kA hkA
      _ = _ := hR.symm
  exact ⟨pl,qr,hL,bothSeamWindow_splice21 hl hr hd⟩

#print axioms nativeKellerMixedBarExteriorTotalFaces_bothSeamsLeibniz_window21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
