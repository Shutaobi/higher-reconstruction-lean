import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftInheritedRightOuter21

/-! Coverage of the original exterior-right product under H_L by
the actual last-B view: no occurrence at nil and the proved
last-B singleton cancellation otherwise. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalLeftInheritedRightOuter_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    ((nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i).map evalBefore).sum=0 := by
  rcases i with ⟨b₀,a₁,⟨c,d,vA,m,u⟩,j,r,e⟩
  have last : NativeHochLastView21 b₀ u := nativeHochLastView21 u
  cases last with
  | nil =>
    change (0 : NativeKellerMixedBarExteriorTotal21 F a b n)+0=0
    exact add_zero 0
  | last u p =>
    exact nativeKellerMixedBarExteriorTotalLeftInheritedRightOuter_append_extra21 F a b
      (⟨c,_,vA,m,u⟩ : NativeGraphKellerIndex21 _ a₁) b₀ j p r e x

#print axioms nativeKellerMixedBarExteriorTotalLeftInheritedRightOuter_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
