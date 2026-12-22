import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The two square paths consisting of the actual right exterior
unary and any one original interior face cancel. The coefficient
of an interior face may change the interior cuts and shapes, but
not the exterior right Hom. Its exact degree rise supplies the
opposite right-exterior phase. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalRightInteriorSquare_twistApply21 {V : Type*} {W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (d : ℤ) (f : V →ₗ[k] W) (x : V) :
    (twist d f) x=twist d (f x) := by
  by_cases h : d%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private theorem totalRightInteriorSquare_readComposition21
    {U : Type*} {V : Type*} {W : Type*} {Z : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (d e : ℤ) (f : U →ₗ[k] V) (g : V →ₗ[k] W) (p : W →ₗ[k] Z)
    (x : U) (y : V) (z : Z)
    (hf : f x=y) (hg : (p.comp g) y=z) :
    p ((twist d g) ((twist e f) x)) = twist d (twist e z) := by
  have h : p (g (f x))=z := (congrArg (fun t => p (g t)) hf).trans hg
  calc
    _ = twist d (p (g ((twist e f) x))) := by
      rw [totalRightInteriorSquare_twistApply21 d g,twist_map]
    _ = twist d (twist e (p (g (f x)))) := by
      rw [totalRightInteriorSquare_twistApply21 e f x,twist_map,twist_map]
    _ = _ := congrArg (fun t => twist d (twist e t)) h

private theorem totalRightInteriorSquare_phaseCancel21 {V : Type*} [AddCommGroup V]
    (τ j σ : ℤ) (x : V) (h : τ+j=(j+σ)+1) :
    twist τ (twist j x)+twist j (twist σ x)=0 := by
  calc
    _ = twist (τ+j) x+twist (j+σ) x :=
      congrArg₂ (fun x y => x+y) (DiagonalRight.twist_sum τ j x).symm (DiagonalRight.twist_sum j σ x).symm
    _ = twist ((j+σ)+1) x+twist (j+σ) x :=
      congrArg (fun d : ℤ => twist d x+twist (j+σ) x) h
    _ = _ := by rw [twist_succ,neg_add_cancel]

private theorem totalRightInteriorSquare_carry_pure21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (J : NativeKellerMixedInternalFace21 F I)
    (j r : ℤ) (o : (L.hom a₁ a).X j) (z : NativeGraphKellerCellInput21 F I) (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorCarryInside21 F a b I J j r (o ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y) := by
  simp only [nativeKellerMixedBarExteriorCarryInside21,TensorProduct.map_tmul,LinearMap.id_apply]

theorem nativeKellerMixedBarExteriorTotalRightInteriorD_cross21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (J : NativeKellerMixedInternalFace21 F i.inner) :
    let fI := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i J
    let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
    let fIR := nativeKellerMixedBarExteriorTotalRightD21 F a b (n+1) fI.target
    let fRI := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fR.target J
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fIR).comp fI.linear +
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRI).comp fR.linear=0 := by
  intro fI fR fIR fRI
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT x bT y w
  let j := i.leftDegree
  let r := i.rightDegree
  let I := i.inner
  let z : NativeGraphKellerCellInput21 F I :=
    nativeHochPureTensor31 (L:=L) I.aPrefix aT ⊗ₜ[k]
      (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix bT)
  let y' := (M.hom b i.rightEnd).d r y
  let σ := j+nativeGraphKellerCellOutDegree21 I 0
  let τ := j+nativeGraphKellerCellOutDegree21 J.target 0
  let carry₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I J j r
  let carry₁ := nativeKellerMixedBarExteriorCarryInside21 F a b I J j (r+1)
  let raw₀ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b I j r
  let raw₁ := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b J.target j r
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fIR.target
  let v : NativeKellerMixedBarGradedExteriorCell21 F a b ((n+1)+1) fIR.target :=
    o ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y')
  let afterR := put.comp raw₁
  let afterI := put.comp carry₁
  have hC₀ : carry₀ w=o ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y) :=
    totalRightInteriorSquare_carry_pure21 F a b I J j r o z y
  have hR₁ : afterR (o ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y))=put v :=
    congrArg put (nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b J.target j r o (J.linear z) y)
  have hR₀ : raw₀ w=o ⊗ₜ[k] (z ⊗ₜ[k] y') :=
    nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b I j r o z y
  have hC₁ : afterI (o ⊗ₜ[k] (z ⊗ₜ[k] y'))=put v :=
    congrArg put (totalRightInteriorSquare_carry_pure21 F a b I J j (r+1) o z y')
  have hIR : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fIR (fI.linear w)=
      twist τ (twist j (put v)) := by
    change put ((twist τ raw₁) ((twist j carry₀) w))=_
    exact totalRightInteriorSquare_readComposition21 τ j carry₀ raw₁ put w
      (o ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y)) (put v) hC₀ hR₁
  have hRI : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRI (fR.linear w)=
      twist j (twist σ (put v)) := by
    change put ((twist j carry₁) ((twist σ raw₀) w))=_
    exact totalRightInteriorSquare_readComposition21 j σ raw₀ carry₁ put w
      (o ⊗ₜ[k] (z ⊗ₜ[k] y')) (put v) hR₀ hC₁
  have hRise : nativeGraphKellerCellOutDegree21 J.target 0=nativeGraphKellerCellOutDegree21 I 0+1 := by
    change nativeGraphKellerCellOutDegree21 J.target 0=nativeGraphKellerCellOutDegree21 i.inner 0+1
    have h := J.degree_match 0
    unfold nativeGraphKellerCellOutDegree21 at h ⊢
    omega
  have hPhase : τ+j=(j+σ)+1 := by
    dsimp only [τ,σ]
    omega
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b fIR (fI.linear w)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRI (fR.linear w)=0
  calc
    _ = twist τ (twist j (put v))+twist j (twist σ (put v)) :=
      congrArg₂ (fun x y => x+y) hIR hRI
    _ = 0 :=
      totalRightInteriorSquare_phaseCancel21 (V:=NativeKellerMixedBarExteriorTotal21 F a b ((n+1)+1))
        τ j σ (put v) hPhase

#print axioms nativeKellerMixedBarExteriorTotalRightInteriorD_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
