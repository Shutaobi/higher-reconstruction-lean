import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! Partition the evaluated sum of the actual exterior-total face list.
The underlying ordered list is unchanged. Splitting its two original
interleaves uses additive commutativity, and keeps all occurrences.
The same formula serves D H, H D, and the once-expanded D². -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalFaces_sum_sectors21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    {V : Type h} [AddCommMonoid V]
    (read : NativeKellerMixedBarExteriorTotalFace21 F a b n i → V) :
    let I := i.inner
    let inside := fun f : NativeKellerMixedInternalFace21 F I =>
      read (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i f)
    let au := (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map (nativeKellerMixedInternalFaceFromA21 F I)
    let am := (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map (nativeKellerMixedInternalFaceFromA21 F I)
    let dB := nativeHochDeg31 I.aPrefix+I.middleDegree
    let bu := (nativeKellerBarSideUnaryFaces21 M I.bSuffix dB).map (nativeKellerMixedInternalFaceFromB21 F I)
    let bm := (nativeKellerBarSideMergeFaces21 M I.bSuffix dB).map (nativeKellerMixedInternalFaceFromB21 F I)
    ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map read).sum =
      read (nativeKellerMixedBarExteriorTotalLeftD21 F a b n i) +
      ((nativeKellerMixedBarExteriorTotalLeftOuterFaces21 F a b n i).map read).sum +
      (au.map inside).sum+(am.map inside).sum+
      ((nativeKellerMixedLeftSeamFaces21 F I).map inside).sum+
      inside (nativeKellerMixedInternalFaceMiddleD21 F I)+
      ((nativeKellerMixedRightSeamFaces21 F I).map inside).sum+
      (bu.map inside).sum+(bm.map inside).sum+
      ((nativeKellerMixedBarExteriorTotalRightOuterFaces21 F a b n i).map read).sum+
      read (nativeKellerMixedBarExteriorTotalRightD21 F a b n i) := by
  intro I inside au am dB bu bm
  unfold nativeKellerMixedBarExteriorTotalFaces21
  simp only [List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_append,List.sum_nil,add_zero]
  unfold nativeKellerMixedBarExteriorTotalInteriorFaces21
  rw [List.map_map]
  unfold nativeKellerMixedInternalFaces21
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,
    nativeKellerOrderedInterleave_map_sum21]
  ac_rfl

#print axioms nativeKellerMixedBarExteriorTotalFaces_sum_sectors21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
