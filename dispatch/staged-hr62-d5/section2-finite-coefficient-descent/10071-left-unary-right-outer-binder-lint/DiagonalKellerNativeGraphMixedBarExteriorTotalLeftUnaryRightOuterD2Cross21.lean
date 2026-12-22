import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21

/-! The original left exterior unary and right exterior product
are two distinct actual faces of TotalD on a last-B cell. Their
raw reads act on opposite ends of exactly that tensor. The right
product phase sees the increased left degree on one route. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftUnaryRightOuter_raw21 {b₁ b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j p r : ℤ) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    let d₀ := nativeKellerMixedBarExteriorLeftOutsideD21 F a b J j r
    let d₁ := nativeKellerMixedBarExteriorLeftOutsideD21 F a b I j (p+r)
    let g₀ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
    let g₁ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ (j+1) (rfl : p+r=p+r)
    d₁.comp g₀=g₁.comp d₀ := by
  intro J d₀ d₁ g₀ g₁
  let n := nativeKellerMixedBarExteriorDegree21 J j r
  let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,J,j,r,rfl⟩
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o v z u e x
  let H := NativeHochShape31.cons (z:=b₁) p (.nil b₀)
  obtain ⟨w,h,hh⟩ := nativeKellerOriginalTupleAppend_exists21 M I.bSuffix H u
  rcases h with ⟨g,punitValue⟩
  cases punitValue
  subst u
  let A := nativeHochPureTensor31 (L:=L) I.aPrefix v
  let B := nativeHochPureTensor31 (L:=M) I.bSuffix w
  let B' := nativeHochPureTensor31 (L:=M) J.bSuffix (nativeHochTupleAppend31 I.bSuffix H w (g,PUnit.unit))
  let X : NativeGraphKellerCellInput21 F I := A ⊗ₜ[k] (z ⊗ₜ[k] B)
  let X' : NativeGraphKellerCellInput21 F J := A ⊗ₜ[k] (z ⊗ₜ[k] B')
  let E := nativeKellerMixedLastBSplit21 F I b₀ p
  let μ := M.m (a:=b) (b:=b₀) (c:=b₁) (rfl : p+r=p+r) g e
  let o' := (L.hom a₁ a).d j o
  let out : NativeKellerMixedBarExteriorCell21 F a b I (j+1) (p+r) := o' ⊗ₜ[k] (X ⊗ₜ[k] μ)
  have hE : X'=E.symm (X ⊗ₜ[k] g) :=
    (E.symm_apply_apply X').symm.trans
      (congrArg E.symm (nativeKellerMixedLastBSplit_pure21 F I A z w g))
  have hG (k₀ : ℤ) (c : (L.hom a₁ a).X k₀) :
      nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ k₀ (rfl : p+r=p+r)
        (c ⊗ₜ[k] (X' ⊗ₜ[k] e)) = c ⊗ₜ[k] (X ⊗ₜ[k] μ) := by
    let raw := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ k₀ (rfl : p+r=p+r)
    exact (congrArg (fun q => raw (c ⊗ₜ[k] (q ⊗ₜ[k] e))) hE).trans
      (nativeKellerMixedBarExteriorRightRawOuter_split21 F a b I b₀ k₀
        (rfl : p+r=p+r) c X g e)
  have hR : d₁ (g₀ x)=out :=
    (congrArg d₁ (hG j o)).trans
      (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b I j (p+r) o (X ⊗ₜ[k] μ))
  have hL : g₁ (d₀ x)=out :=
    (congrArg g₁ (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b J j r o (X' ⊗ₜ[k] e))).trans
      (hG (j+1) o')
  exact hR.trans hL.symm

private theorem totalLeftUnaryRightOuter_signed21 {X Y Z W : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    (σ τ : ℤ) (hτ : τ=σ+1)
    (d₀ : X →ₗ[k] Z) (d₁ : Y →ₗ[k] W) (g₀ : X →ₗ[k] Y) (g₁ : Z →ₗ[k] W)
    (h : d₁.comp g₀=g₁.comp d₀) (x : X) :
    (-(twist τ g₁)) (d₀ x)= -(d₁ ((-(twist σ g₀)) x)) := by
  have hx : d₁ (g₀ x)=g₁ (d₀ x) := LinearMap.congr_fun h x
  rw [hτ,twist_succ]
  by_cases hs : σ%2=0 <;> simp [twist,hs,hx]

theorem nativeKellerMixedBarExteriorTotalLeftUnaryRightOuter_cross21 {n : ℤ} {b₁ b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₁ a₁) (j p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (nativeKellerMixedAppendLastB21 I b₀ p) j r=n) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,J,j,r,e⟩
    let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    let fR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ j p r e
    let fLR := nativeKellerMixedBarExteriorTotalRightOuterFace21 F a b I b₀ (j+1) p r fL.target.total
    let fRL := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) fR.target
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL).comp fR.linear+
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR).comp fL.linear=0 := by
  intro J i fL fR fLR fRL
  apply LinearMap.ext
  intro x
  let d₀ := nativeKellerMixedBarExteriorLeftOutsideD21 F a b J j r
  let d₁ := nativeKellerMixedBarExteriorLeftOutsideD21 F a b I j (p+r)
  let g₀ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ j (rfl : p+r=p+r)
  let g₁ := nativeKellerMixedBarExteriorRightRawOuter21 F a b I b₀ (j+1) (rfl : p+r=p+r)
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  let τ := (j+1)+nativeGraphKellerCellOutDegree21 I 0
  have hτ : τ=σ+1 := by
    change (j+1)+nativeGraphKellerCellOutDegree21 I 0=(j+nativeGraphKellerCellOutDegree21 I 0)+1
    omega
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fRL.target
  let y := fRL.linear (fR.linear x)
  have hy : fLR.linear (fL.linear x)= -y :=
    totalLeftUnaryRightOuter_signed21 σ τ hτ d₀ d₁ g₀ g₁
      (totalLeftUnaryRightOuter_raw21 F a b (b₀:=b₀) I j p r) x
  change put y+put (fLR.linear (fL.linear x))=0
  calc
    _ = put y+put (-y) := congrArg (fun z => put y+put z) hy
    _ = put y+ -(put y) := congrArg (fun z => put y+z) (map_neg put y)
    _ = _ := add_neg_cancel _

#print axioms nativeKellerMixedBarExteriorTotalLeftUnaryRightOuter_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
