import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! An equality of original B suffixes identifies their actual
exterior-total readers. The cast can be made in the B tensor slot
before the other three tensor lifts and the old signed phase.
This is the dependent target transport for the inserted right unary. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorRightSuffixCast21 {x y : T}
    {v v' : NativeHochShape31 T x y} (h : v=v') :
    nativeHochTensor31 M v →ₗ[k] nativeHochTensor31 M v' := by
  cases h
  exact LinearMap.id

def nativeKellerMixedBarExteriorRightSuffixLift21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ) {v : NativeHochShape31 T b₀ I.cutB}
    (g : nativeHochTensor31 M I.bSuffix →ₗ[k] nativeHochTensor31 M v) :
    NativeKellerMixedBarExteriorCell21 F a b I j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b
        (⟨I.cutA,I.cutB,I.aPrefix,I.middleDegree,v⟩ : NativeGraphKellerIndex21 b₀ a₁) j r :=
  let O := (L.hom a₁ a).X j
  let A := nativeHochTensor31 L I.aPrefix
  let P := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree
  let R := (M.hom b b₀).X r
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map
      (TensorProduct.map (LinearMap.id : A →ₗ[k] A) (TensorProduct.map (LinearMap.id : P →ₗ[k] P) g))
      (LinearMap.id : R →ₗ[k] R))

theorem nativeKellerMixedBarExteriorTotalRightSuffixRead_cast21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (n j r d : ℤ)
    {v v' : NativeHochShape31 T b₀ I.cutB} (h : v=v')
    (g : nativeHochTensor31 M I.bSuffix →ₗ[k] nativeHochTensor31 M v) :
    let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨I.cutA,I.cutB,I.aPrefix,I.middleDegree,v⟩
    let J' : NativeGraphKellerIndex21 b₀ a₁ := ⟨I.cutA,I.cutB,I.aPrefix,I.middleDegree,v'⟩
    (nativeKellerMixedBarExteriorTotalRead21 F a b n J j r).comp
      (twist d (nativeKellerMixedBarExteriorRightSuffixLift21 F a b I j r g)) =
    (nativeKellerMixedBarExteriorTotalRead21 F a b n J' j r).comp
      (twist d (nativeKellerMixedBarExteriorRightSuffixLift21 F a b I j r
        ((nativeKellerMixedBarExteriorRightSuffixCast21 (M:=M) h).comp g))) := by
  cases h
  simp only [nativeKellerMixedBarExteriorRightSuffixCast21,LinearMap.id_comp]

#print axioms nativeKellerMixedBarExteriorTotalRightSuffixRead_cast21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
