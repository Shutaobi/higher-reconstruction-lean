import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! Each repeated exterior unary path in the original D squared
vanishes by the actual cochain square on its unchanged Hom. The
right path uses the same exterior phase at both occurrences. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalLeftOutsideD_square21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let f := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    let g := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) f.target
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g).comp f.linear=0 := by
  intro f g
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT x bT y w
  let C := i.inner
  let z : NativeGraphKellerCellInput21 F C :=
    nativeHochPureTensor31 (L:=L) C.aPrefix aT ⊗ₜ[k]
      (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) C.bSuffix bT)
  let j := i.leftDegree
  let r := i.rightDegree
  let o' := (L.hom i.leftEnd a).d j o
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) g.target
  have h₀ : f.linear w=o' ⊗ₜ[k] (z ⊗ₜ[k] y) :=
    nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b C j r o (z ⊗ₜ[k] y)
  have h₁ : g.linear (o' ⊗ₜ[k] (z ⊗ₜ[k] y))=0 :=
    (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b C (j+1) r o' (z ⊗ₜ[k] y)).trans (by
      have h : (L.hom i.leftEnd a).d (j+1) o'=0 := (L.hom i.leftEnd a).dd j o
      rw [h,TensorProduct.zero_tmul])
  change put (g.linear (f.linear w))=0
  exact (congrArg put ((congrArg g.linear h₀).trans h₁)).trans (map_zero _)

theorem nativeKellerMixedBarExteriorTotalRightOutsideD_square21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    let f := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let g := nativeKellerMixedBarExteriorTotalRightD21 F a b (n+1) f.target
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b g).comp f.linear=0 := by
  intro f g
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT x bT y w
  let C := i.inner
  let z : NativeGraphKellerCellInput21 F C :=
    nativeHochPureTensor31 (L:=L) C.aPrefix aT ⊗ₜ[k]
      (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) C.bSuffix bT)
  let j := i.leftDegree
  let r := i.rightDegree
  let y' := (M.hom b i.rightEnd).d r y
  let σ := j+nativeGraphKellerCellOutDegree21 C 0
  let raw₀ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b C j r
  let raw₁ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b C j (r+1)
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) g.target
  have h₀ : raw₀ w=o ⊗ₜ[k] (z ⊗ₜ[k] y') :=
    nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b C j r o z y
  have h₁ : raw₁ (o ⊗ₜ[k] (z ⊗ₜ[k] y'))=0 :=
    (nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b C j (r+1) o z y').trans (by
      have h : (M.hom b i.rightEnd).d (r+1) y'=0 := (M.hom b i.rightEnd).dd r y
      simp only [h,TensorProduct.tmul_zero])
  have hRaw : raw₁ (raw₀ w)=0 := (congrArg raw₁ h₀).trans h₁
  change put ((twist σ raw₁) ((twist σ raw₀) w))=0
  have hSigned : (twist σ raw₁) ((twist σ raw₀) w)=0 := by
    by_cases hσ : σ%2=0
    · simpa only [twist,if_pos hσ] using hRaw
    · simp only [twist,if_neg hσ,LinearMap.neg_apply,map_neg,neg_neg,hRaw]
  exact (congrArg put hSigned).trans (map_zero _)

#print axioms nativeKellerMixedBarExteriorTotalLeftOutsideD_square21
#print axioms nativeKellerMixedBarExteriorTotalRightOutsideD_square21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
