import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerLiteralHom21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMiddleUnary21

/-! Actual one-P internal faces on the original Keller Hom operand
index. An entry retains its target index and map, and directly
certifies the output-degree cast for every cochain degree. The
unary roster has the A entries, the genuine unsuspended P entry,
and the B entries, in their original order. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

structure NativeKellerMixedInternalFace21 (I : NativeGraphKellerIndex21 b₀ a₁) where
  target : NativeGraphKellerIndex21 b₀ a₁
  degree_match : ∀ q : ℤ, nativeGraphKellerCellOutDegree21 target q = nativeGraphKellerCellOutDegree21 I (q+1)
  linear : NativeGraphKellerCellInput21 F I →ₗ[k] NativeGraphKellerCellInput21 F target

def nativeKellerMixedInternalFaceFromA21 (I : NativeGraphKellerIndex21 b₀ a₁)
    (J : NativeKellerBarSideFace21 L I.aPrefix) : NativeKellerMixedInternalFace21 F I where
  target := ⟨I.cutA,I.cutB,J.target,I.middleDegree,I.bSuffix⟩
  degree_match := by
    intro q
    change (nativeHochDeg31 J.target+(I.middleDegree+nativeHochDeg31 I.bSuffix))+q =
      (nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+(q+1)
    rw [J.rises]
    omega
  linear := TensorProduct.map J.linear LinearMap.id

def nativeKellerMixedInternalFaceFromB21 (I : NativeGraphKellerIndex21 b₀ a₁)
    (J : NativeKellerBarSideFace21 M I.bSuffix) : NativeKellerMixedInternalFace21 F I where
  target := ⟨I.cutA,I.cutB,I.aPrefix,I.middleDegree,J.target⟩
  degree_match := by
    intro q
    change (nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 J.target))+q =
      (nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+(q+1)
    rw [J.rises]
    omega
  linear := TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id J.linear)

def nativeKellerMixedInternalFaceMiddleD21 (I : NativeGraphKellerIndex21 b₀ a₁) :
    NativeKellerMixedInternalFace21 F I where
  target := ⟨I.cutA,I.cutB,I.aPrefix,I.middleDegree+1,I.bSuffix⟩
  degree_match := by
    intro q
    change (nativeHochDeg31 I.aPrefix+(I.middleDegree+1+nativeHochDeg31 I.bSuffix))+q =
      (nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+(q+1)
    omega
  linear := nativeKellerMixedMiddleTensorD21 F I.aPrefix I.bSuffix I.middleDegree

def nativeKellerMixedUnaryFaces21 (I : NativeGraphKellerIndex21 b₀ a₁) :
    List (NativeKellerMixedInternalFace21 F I) :=
  (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map (nativeKellerMixedInternalFaceFromA21 F I) ++
    (nativeKellerMixedInternalFaceMiddleD21 F I ::
      (nativeKellerBarSideUnaryFaces21 M I.bSuffix (nativeHochDeg31 I.aPrefix+I.middleDegree)).map
        (nativeKellerMixedInternalFaceFromB21 F I))

theorem nativeKellerMixedUnaryFaces_count21 (I : NativeGraphKellerIndex21 b₀ a₁) :
    (nativeKellerMixedUnaryFaces21 F I).length =
      nativeHochLength31 I.aPrefix+(nativeHochLength31 I.bSuffix+1) := by
  simp only [nativeKellerMixedUnaryFaces21,List.length_append,List.length_cons,List.length_map,
    nativeKellerBarSideUnaryFaces_count21]

#print axioms nativeKellerMixedInternalFaceFromA21
#print axioms nativeKellerMixedInternalFaceFromB21
#print axioms nativeKellerMixedInternalFaceMiddleD21
#print axioms nativeKellerMixedUnaryFaces_count21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
