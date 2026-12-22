import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedUnaryFaces21
import HigherReconstruction.DiagonalKellerNativeHochBarSideMergeFaces21

/-! The original consecutive pure A pairs and consecutive pure B
pairs as typed faces of the same one-P input index, without its
two mixed seams. B is reached after the original A word and the
unsuspended middle degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

def nativeKellerMixedPureMergeFaces21 (I : NativeGraphKellerIndex21 b₀ a₁) :
    List (NativeKellerMixedInternalFace21 F I) :=
  (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map (nativeKellerMixedInternalFaceFromA21 F I) ++
    (nativeKellerBarSideMergeFaces21 M I.bSuffix (nativeHochDeg31 I.aPrefix+I.middleDegree)).map
      (nativeKellerMixedInternalFaceFromB21 F I)

theorem nativeKellerMixedPureMergeFaces_count21 (I : NativeGraphKellerIndex21 b₀ a₁) :
    (nativeKellerMixedPureMergeFaces21 F I).length =
      (nativeHochLength31 I.aPrefix-1)+(nativeHochLength31 I.bSuffix-1) := by
  simp only [nativeKellerMixedPureMergeFaces21,List.length_append,List.length_map,nativeKellerBarSideMergeFaces_count21]

#print axioms nativeKellerMixedPureMergeFaces21
#print axioms nativeKellerMixedPureMergeFaces_count21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
