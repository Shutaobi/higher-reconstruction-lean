import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalUnilateralProject21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalSection21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugment21V2

/-! On the same nil/nil tensor, the original right-then-left
unilateral composition is exactly the original total augmentation
followed by its literal two-unit section. The center is never
resuspended, and the two products are taken in the original order. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalUnilateral_comp_nil_pure21 {n : ℤ}
    (c : S) (d : T) (j m r : ℤ) (e : j+(m+r)=n)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    let I : NativeGraphKellerIndex21 d c := ⟨c,d,.nil c,m,.nil d⟩
    let eI : nativeKellerMixedBarExteriorDegree21 I j r=n := by
      change j+((0+(m+0))+0+r)=n
      omega
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨d,c,I,j,r,eI⟩
    let z₀ : NativeKellerMixedBarExteriorCell21 F a b I j r :=
      o ⊗ₜ[k] (((nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit) ⊗ₜ[k]
        (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit)) ⊗ₜ[k] y)
    let w := nativeKellerMixedBarExteriorTotalPut21 F a b n i z₀
    nativeKellerMixedBarExteriorTotalLeftProject21 F a b n
      (nativeKellerMixedBarExteriorTotalRightProject21 F a b n w) =
      nativeKellerMixedBarExteriorTotalSection21 F a b n
        (nativeKellerMixedBarExteriorTotalAugment21 F a b n w) := by
  cases e
  intro I eI i z₀ w
  let q := j+(m+r)
  let v := times F (A:=Sum.inr b) (B:=Sum.inr d) (C:=Sum.inl c) (rfl : m+r=m+r) x y
  let z := times F (A:=Sum.inr b) (B:=Sum.inl c) (C:=Sum.inl a) (rfl : j+(m+r)=q) o v
  let α := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
  let β := nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit
  let augR := nativeKellerMixedBarExteriorRightNilAug21 F a b (b₁:=d) (.nil c) j (rfl : m+r=m+r)
  let secR := nativeKellerMixedBarExteriorRightNilSection21 F a b (.nil c) j (m+r)
  let tR : NativeKellerMixedBarExteriorCell21 F a b (⟨c,b,.nil c,m+r,.nil b⟩ :
      NativeGraphKellerIndex21 b c) j 0 := o ⊗ₜ[k] ((α ⊗ₜ[k] (v ⊗ₜ[k] β)) ⊗ₜ[k] M.id b)
  let iR := nativeKellerMixedBarExteriorTotalRightNilTarget21 b (.nil c) j m r eI
  have hAugR : augR z₀=o ⊗ₜ[k] (α ⊗ₜ[k] v) :=
    nativeKellerMixedBarExteriorRightNilAug_pure21 F a b (.nil c) j (rfl : m+r=m+r) o α x y
  have hR : nativeKellerMixedBarExteriorTotalRightProject21 F a b q w =
      nativeKellerMixedBarExteriorTotalPut21 F a b q iR tR :=
    (nativeKellerMixedBarExteriorTotalRightProject_nil21 F a b (.nil c) j m r eI z₀).trans
      (congrArg (nativeKellerMixedBarExteriorTotalPut21 F a b q iR)
        ((congrArg secR hAugR).trans (nativeKellerMixedBarExteriorRightNilSection_pure21 F a b (.nil c) j (m+r) o α v)))
  let eR : nativeKellerMixedBarExteriorDegree21 (⟨c,b,.nil c,m+r,.nil b⟩ : NativeGraphKellerIndex21 b c) j 0=q :=
    iR.total
  let iLR := nativeKellerMixedBarExteriorTotalLeftNilTarget21 a (.nil b) j (m+r) 0 eR
  let augL := nativeKellerMixedBarExteriorLeftNilAug21 F a b (c:=c) (.nil b) 0 (rfl : j+(m+r)=q)
  let secL := nativeKellerMixedBarExteriorLeftNilSection21 F a b (.nil b) q 0
  have hAugL : augL tR=(z ⊗ₜ[k] β) ⊗ₜ[k] M.id b :=
    nativeKellerMixedBarExteriorLeftNilAug_pure21 F a b (.nil b) 0 (rfl : j+(m+r)=q) o v β (M.id b)
  have hSecL : secL (augL tR)=nativeKellerMixedBarExteriorTotalSectionCell21 F a b q z :=
    (congrArg secL hAugL).trans
      ((nativeKellerMixedBarExteriorLeftNilSection_pure21 F a b (.nil b) q 0 z β (M.id b)).trans
        (nativeKellerMixedBarExteriorTotalSectionCell_pure21 F a b q z).symm)
  have hL : nativeKellerMixedBarExteriorTotalLeftProject21 F a b q
        (nativeKellerMixedBarExteriorTotalPut21 F a b q iR tR) =
      nativeKellerMixedBarExteriorTotalSection21 F a b q z :=
    (nativeKellerMixedBarExteriorTotalLeftProject_nil21 F a b (.nil b) j (m+r) 0 eR tR).trans
      (congrArg (nativeKellerMixedBarExteriorTotalPut21 F a b q iLR) hSecL)
  let i₀ := nativeKellerMixedBarExteriorTotalZeroIndex21 c d j m r (rfl : j+(m+r)=q)
  have hp : nativeKellerMixedBarExteriorTotalZeroProject21 F a b q w =
      nativeKellerMixedBarZeroPure21 F a b q i₀ o x y :=
    nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b c d j m r eI (rfl : j+(m+r)=q) o x y
  have hε : nativeKellerMixedBarExteriorTotalAugment21 F a b q w=z :=
    (congrArg (nativeKellerMixedBarZeroAug21 F a b q) hp).trans
      (nativeKellerMixedBarZeroAug_pure21 F a b q i₀ o x y)
  exact (congrArg (nativeKellerMixedBarExteriorTotalLeftProject21 F a b q) hR).trans
    (hL.trans (congrArg (nativeKellerMixedBarExteriorTotalSection21 F a b q) hε.symm))

#print axioms nativeKellerMixedBarExteriorTotalUnilateral_comp_nil_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
