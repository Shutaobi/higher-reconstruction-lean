import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The original right exterior unary versus the left exterior
product on a head-A cell. The raw maps affect opposite ends.
After the left product, the right unary phase rises by one even
though the entire suspended A-head, not just its degree, is removed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightUnaryLeftOuter_raw21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let g₀ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
    let g₁ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I (r+1) (rfl : j+p=j+p)
    let d₀ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b J j r
    let d₁ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I (j+p) r
    d₁.comp g₀=g₁.comp d₀ := by
  intro J g₀ g₁ d₀ d₁
  let n := nativeKellerMixedBarExteriorDegree21 J j r
  let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,J,j,r,rfl⟩
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o u z v e x
  rcases u with ⟨g,u⟩
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix u
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix v
  let X : NativeGraphKellerCellInput21 F I := A ⊗ₜ[k] (z ⊗ₜ[k] B)
  let X' : NativeGraphKellerCellInput21 F J := (g ⊗ₜ[k] A) ⊗ₜ[k] (z ⊗ₜ[k] B)
  let μ := L.m (a:=a₁) (b:=a₂) (c:=a) (rfl : j+p=j+p) o g
  let e' := (M.hom b b₀).d r e
  let out : NativeKellerMixedBarExteriorCell21 F a b I (j+p) (r+1) := μ ⊗ₜ[k] (X ⊗ₜ[k] e')
  have hL : d₁ (g₀ x)=out :=
    (congrArg d₁ (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I r
      (rfl : j+p=j+p) o g A (z ⊗ₜ[k] B) e)).trans
      (nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b I (j+p) r μ X e)
  have hR : g₁ (d₀ x)=out :=
    (congrArg g₁ (nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b J j r o X' e)).trans
      (nativeKellerMixedBarExteriorLeftOuter_pure21 F a b (a₂:=a₂) I (r+1)
        (rfl : j+p=j+p) o g A (z ⊗ₜ[k] B) e')
  exact hL.trans hR.symm

private theorem totalRightUnaryLeftOuter_signed21 {X Y Z W : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    (j σ τ : ℤ) (hτ : τ=σ+1)
    (g₀ : X →ₗ[k] Y) (g₁ : Z →ₗ[k] W) (d₀ : X →ₗ[k] Z) (d₁ : Y →ₗ[k] W)
    (h : d₁.comp g₀=g₁.comp d₀) (x : X) :
    (twist τ d₁) ((twist j g₀) x)= -((twist j g₁) ((twist σ d₀) x)) := by
  have hx : d₁ (g₀ x)=g₁ (d₀ x) := LinearMap.congr_fun h x
  rw [hτ,twist_succ]
  by_cases hj : j%2=0 <;> by_cases hs : σ%2=0 <;> simp [twist,hj,hs,hx]

theorem nativeKellerMixedBarExteriorTotalRightUnaryLeftOuter_cross21 {n : ℤ} {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeGraphKellerIndexPrepend21 a₂ p I) j r=n) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,J,j,r,e⟩
    let fL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p r e
    let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let fLR := nativeKellerMixedBarExteriorTotalRightD21 F a b (n+1) fL.target
    let fRL := nativeKellerMixedBarExteriorTotalLeftOuterFace21 F a b (a₂:=a₂) I j p (r+1) fR.target.total
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL).comp fR.linear+
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR).comp fL.linear=0 := by
  intro J i fL fR fLR fRL
  apply LinearMap.ext
  intro x
  let g₀ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let g₁ := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I (r+1) (rfl : j+p=j+p)
  let d₀ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b J j r
  let d₁ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I (j+p) r
  let σ := j+nativeGraphKellerCellOutDegree21 J 0
  let τ := (j+p)+nativeGraphKellerCellOutDegree21 I 0
  have hτ : τ=σ+1 := by
    change (j+p)+((nativeHochDeg31 I.aPrefix+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0) =
      (j+(((p-1+nativeHochDeg31 I.aPrefix)+(I.middleDegree+nativeHochDeg31 I.bSuffix))+0))+1
    omega
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fRL.target
  let y := fRL.linear (fR.linear x)
  have hy : fLR.linear (fL.linear x)= -y :=
    totalRightUnaryLeftOuter_signed21 j σ τ hτ g₀ g₁ d₀ d₁
      (totalRightUnaryLeftOuter_raw21 F a b (a₂:=a₂) I j p r) x
  change put y+put (fLR.linear (fL.linear x))=0
  calc
    _ = put y+put (-y) := congrArg (fun z => put y+put z) hy
    _ = put y+ -(put y) := congrArg (fun z => put y+z) (map_neg put y)
    _ = _ := add_neg_cancel _

#print axioms nativeKellerMixedBarExteriorTotalRightUnaryLeftOuter_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
