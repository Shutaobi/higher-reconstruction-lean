import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalUnilateralCompNil21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugmentHigh21V2

/-! The original endomorphism i epsilon is the composition of the two
actual unilateral defects, with the right defect applied first.
Positive shapes vanish by the corresponding literal support guard.
Only the original nil/nil tensor equality needs tensor extension. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped DirectSum

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftUnilateral_put_pos21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (h : 0<nativeHochLength31 i.inner.aPrefix)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalLeftProject21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)=0 := by
  rw [nativeKellerMixedBarExteriorTotalLeftProject_put21]
  rcases i with ⟨b₀,a₁,⟨c,d,v,uM,uB⟩,j,r,e⟩
  cases v with
  | nil =>
    change (0 : ℕ)<0 at h
    omega
  | cons _ _ => rfl

private theorem totalRightUnilateral_put_pos21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (h : 0<nativeHochLength31 i.inner.bSuffix)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalRightProject21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)=0 := by
  rw [nativeKellerMixedBarExteriorTotalRightProject_put21]
  rcases i with ⟨b₀,a₁,⟨c,d,uA,uM,v⟩,j,r,e⟩
  cases v with
  | nil =>
    change (0 : ℕ)<0 at h
    omega
  | cons _ _ => rfl

theorem nativeKellerMixedBarExteriorTotalUnilateral_comp21 (n : ℤ) :
    (nativeKellerMixedBarExteriorTotalLeftProject21 F a b n).comp
      (nativeKellerMixedBarExteriorTotalRightProject21 F a b n) =
    (nativeKellerMixedBarExteriorTotalSection21 F a b n).comp
      (nativeKellerMixedBarExteriorTotalAugment21 F a b n) := by
  apply DirectSum.linearMap_ext
  intro i
  by_cases hB : 0<nativeHochLength31 i.inner.bSuffix
  · apply LinearMap.ext
    intro t
    let w := nativeKellerMixedBarExteriorTotalPut21 F a b n i t
    change nativeKellerMixedBarExteriorTotalLeftProject21 F a b n
        (nativeKellerMixedBarExteriorTotalRightProject21 F a b n w) =
      nativeKellerMixedBarExteriorTotalSection21 F a b n
        (nativeKellerMixedBarExteriorTotalAugment21 F a b n w)
    have hP : 0<nativeKellerMixedBarInteriorArity21 i.inner := by
      unfold nativeKellerMixedBarInteriorArity21
      omega
    rw [totalRightUnilateral_put_pos21 F a b n i hB t,
      nativeKellerMixedBarExteriorTotalAugment_put_arityPos21 F a b n i hP t]
    simp only [map_zero]
  · rcases i with ⟨b₀,a₁,⟨c,d,v,m,u⟩,j,r,e⟩
    cases u with
    | cons _ u =>
      exfalso
      apply hB
      change (0 : ℕ)<nativeHochLength31 u+1
      omega
    | nil =>
      by_cases hA : 0<nativeHochLength31 v
      · let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,⟨c,b₀,v,m,.nil b₀⟩,j,r,e⟩
        apply LinearMap.ext
        intro t
        let w := nativeKellerMixedBarExteriorTotalPut21 F a b n i t
        change nativeKellerMixedBarExteriorTotalLeftProject21 F a b n
            (nativeKellerMixedBarExteriorTotalRightProject21 F a b n w) =
          nativeKellerMixedBarExteriorTotalSection21 F a b n
            (nativeKellerMixedBarExteriorTotalAugment21 F a b n w)
        let iR := nativeKellerMixedBarExteriorTotalRightNilTarget21 b v j m r e
        let tR : NativeKellerMixedBarGradedExteriorCell21 F a b n iR :=
          nativeKellerMixedBarExteriorRightNilSection21 F a b v j (m+r)
            (nativeKellerMixedBarExteriorRightNilAug21 F a b (b₁:=b₀) v j (rfl : m+r=m+r) t)
        have hR : nativeKellerMixedBarExteriorTotalRightProject21 F a b n w =
            nativeKellerMixedBarExteriorTotalPut21 F a b n iR tR :=
          nativeKellerMixedBarExteriorTotalRightProject_nil21 F a b v j m r e t
        have hL : nativeKellerMixedBarExteriorTotalLeftProject21 F a b n
            (nativeKellerMixedBarExteriorTotalPut21 F a b n iR tR)=0 :=
          totalLeftUnilateral_put_pos21 F a b n iR hA tR
        have hP : 0<nativeKellerMixedBarInteriorArity21 i.inner := by
          change (0 : ℕ)<nativeHochLength31 v+0
          omega
        rw [hR,hL,nativeKellerMixedBarExteriorTotalAugment_put_arityPos21 F a b n i hP t,map_zero]
      · cases v with
        | cons _ v =>
          exfalso
          apply hA
          change (0 : ℕ)<nativeHochLength31 v+1
          omega
        | nil =>
          let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,c,⟨c,b₀,.nil c,m,.nil b₀⟩,j,r,e⟩
          apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
          intro o A x B y
          cases A
          cases B
          have hN : j+(m+r)=n := by
            have h := e
            change j+((0+(m+0))+0+r)=n at h
            omega
          exact nativeKellerMixedBarExteriorTotalUnilateral_comp_nil_pure21 F a b c b₀ j m r hN o x y

#print axioms nativeKellerMixedBarExteriorTotalUnilateral_comp21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
