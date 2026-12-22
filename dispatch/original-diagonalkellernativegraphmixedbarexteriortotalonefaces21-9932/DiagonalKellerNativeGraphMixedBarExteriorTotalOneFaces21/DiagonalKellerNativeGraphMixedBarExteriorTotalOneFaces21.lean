import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! Each literal one-letter exterior cell has exactly six actual
differential faces. The genuine exterior and seam retain the old
order; the other four are unary and remain at positive arity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalFaces_leftOne21 {n : ℤ}
    (c a₁ : S) (d : T) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeGraphKellerIndexPrepend21 a₁ p (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c)) j r=n) :
    let I : NativeGraphKellerIndex21 d c := ⟨c,d,.nil c,m,.nil d⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨d,a₁,nativeGraphKellerIndexPrepend21 a₁ p I,j,r,e⟩
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      [nativeKellerMixedBarExteriorTotalLeftD21 F a b n i,
       nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b I j p r e,
       inside (nativeKellerMixedInternalFaceFromA21 F i.inner (nativeKellerBarSideUnaryHead21 L (.nil c) 0 p)),
       inside (nativeKellerMixedLeftSeamFace21 F (a₀:=c) (.nil a₁) (.nil d) p m),
       inside (nativeKellerMixedInternalFaceMiddleD21 F i.inner),
       nativeKellerMixedBarExteriorTotalRightD21 F a b n i] :=
  rfl

theorem nativeKellerMixedBarExteriorTotalFaces_rightOne21 {n : ℤ}
    (c : S) (d b₀ : T) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (nativeKellerMixedAppendLastB21 (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c) b₀ p) j r=n) :
    let I : NativeGraphKellerIndex21 d c := ⟨c,d,.nil c,m,.nil d⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,c,nativeKellerMixedAppendLastB21 I b₀ p,j,r,e⟩
    let inside := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      [nativeKellerMixedBarExteriorTotalLeftD21 F a b n i,
       inside (nativeKellerMixedInternalFaceMiddleD21 F i.inner),
       inside (nativeKellerMixedRightSeamFace21 F (.nil c) (.nil b₀) m p),
       inside (nativeKellerMixedInternalFaceFromB21 F i.inner
         (nativeKellerBarSideUnaryHead21 M (.nil b₀) (nativeHochDeg31 i.inner.aPrefix+i.inner.middleDegree) p)),
       nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e,
       nativeKellerMixedBarExteriorTotalRightD21 F a b n i] :=
  rfl

#print axioms nativeKellerMixedBarExteriorTotalFaces_leftOne21
#print axioms nativeKellerMixedBarExteriorTotalFaces_rightOne21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
