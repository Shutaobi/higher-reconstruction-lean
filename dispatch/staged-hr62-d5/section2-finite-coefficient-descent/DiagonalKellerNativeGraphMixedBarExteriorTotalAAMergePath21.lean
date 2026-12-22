import HigherReconstruction.DiagonalKellerNativeHochBarSidePairDoublePositions21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalPureAPairRank21

/-! Realize each two-position native A-merge schedule in the exact
nested exterior Total roster. In particular the second lookup
is on the target index of the first actual face, with the full
exterior-left offset recomputed at that target. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalAAMergePath21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (q : NativeKellerSidePairDoublePosition21 L i.inner.aPrefix 0) :
    Σ f : NativeKellerMixedBarExteriorTotalFace21 F a b n i,
      NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target :=
  let A := nativeKellerSidePairIndexedFace21 L 0 q.1
  let B := nativeKellerSidePairIndexedFace21 L 0 q.2
  let U := nativeKellerMixedInternalFaceFromA21 F i.inner A
  let V := nativeKellerMixedInternalFaceFromA21 F U.target B
  let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
  let g := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f.target V
  ⟨f,g⟩

theorem nativeKellerMixedBarExteriorTotalD2_AAMergePath_ranks21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (q : NativeKellerSidePairDoublePosition21 L i.inner.aPrefix 0) :
    let fg := nativeKellerMixedBarExteriorTotalAAMergePath21 F a b n i q
    let pre {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      nativeKellerMixedBarExteriorTotalLeftD21 F a b N z ::
        nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b N z
    (nativeKellerMixedBarExteriorTotalFaces21 F a b n i)[(pre i).length+(2*q.1.val+1)]?=some fg.1 ∧
      (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) fg.1.target)
        [(pre fg.1.target).length+(2*q.2.val+1)]?=some fg.2 := by
  intro fg pre
  let A : NativeKellerSidePairSite21 i.inner.aPrefix := nativeKellerSidePairSiteAt21 q.1
  let B : NativeKellerSidePairSite21 fg.1.target.inner.aPrefix := nativeKellerSidePairSiteAt21 q.2
  exact ⟨nativeKellerMixedBarExteriorTotalFaces_ApairAt21 F a b n i q.1.val A
      (nativeKellerSidePairSites_getAt21 q.1),
    nativeKellerMixedBarExteriorTotalFaces_ApairAt21 F a b (n+1) fg.1.target q.2.val B
      (nativeKellerSidePairSites_getAt21 q.2)⟩

#print axioms nativeKellerMixedBarExteriorTotalAAMergePath21
#print axioms nativeKellerMixedBarExteriorTotalD2_AAMergePath_ranks21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
