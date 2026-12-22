import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The exterior-left unary and an arbitrary original inside face
cancel in the true twice-expanded differential. The two raw maps
act on distinct tensor positions with the same final index, and
putting the left unary first changes the inside phase from j to j+1. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftInteriorSquare_twistRead21 {X : Type*} {Y : Type*} {Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (j : ℤ) (f : X →ₗ[k] Y) (p : Y →ₗ[k] Z) (x : X) :
    p ((twist j f) x)=twist j (p (f x)) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply,map_neg]

private theorem totalLeftInteriorSquare_carry_pure21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (J : NativeKellerMixedInternalFace21 F I)
    (j r : ℤ) (o : (L.hom a₁ a).X j) (z : NativeGraphKellerCellInput21 F I) (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorCarryInside21 F a b I J j r (o ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y) := by
  simp only [nativeKellerMixedBarExteriorCarryInside21,TensorProduct.map_tmul,LinearMap.id_apply]

theorem nativeKellerMixedBarExteriorTotalLeftInteriorD_cross21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (J : NativeKellerMixedInternalFace21 F i.inner) :
    let fI := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i J
    let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
    let fIL := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) fI.target
    let fLI := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fL.target J
    (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fIL).comp fI.linear +
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLI).comp fL.linear=0 := by
  intro fI fL fIL fLI
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT x bT y w
  let j := i.leftDegree
  let r := i.rightDegree
  let I := i.inner
  let z : NativeGraphKellerCellInput21 F I :=
    nativeHochPureTensor31 (L:=L) I.aPrefix aT ⊗ₜ[k]
      (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) I.bSuffix bT)
  let o' := (L.hom i.leftEnd a).d j o
  let carry₀ := nativeKellerMixedBarExteriorCarryInside21 F a b I J j r
  let carry₁ := nativeKellerMixedBarExteriorCarryInside21 F a b I J (j+1) r
  let raw₀ := nativeKellerMixedBarExteriorLeftOutsideD21 F a b I j r
  let raw₁ := nativeKellerMixedBarExteriorLeftOutsideD21 F a b J.target j r
  let put := nativeKellerMixedBarExteriorTotalPut21 F a b ((n+1)+1) fIL.target
  let v : NativeKellerMixedBarGradedExteriorCell21 F a b ((n+1)+1) fIL.target :=
    o' ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y)
  let afterL := put.comp raw₁
  have hC₀ : carry₀ w=o ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y) :=
    totalLeftInteriorSquare_carry_pure21 F a b I J j r o z y
  have hL₁ : afterL (o ⊗ₜ[k] ((J.linear z) ⊗ₜ[k] y))=put v :=
    congrArg put (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b J.target j r o ((J.linear z) ⊗ₜ[k] y))
  have hL₀ : raw₀ w=o' ⊗ₜ[k] (z ⊗ₜ[k] y) :=
    nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b I j r o (z ⊗ₜ[k] y)
  have hC₁ : carry₁ (o' ⊗ₜ[k] (z ⊗ₜ[k] y))=v :=
    totalLeftInteriorSquare_carry_pure21 F a b I J (j+1) r o' z y
  have hIL : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fIL (fI.linear w)=twist j (put v) := by
    change afterL ((twist j carry₀) w)=_
    exact (totalLeftInteriorSquare_twistRead21 j carry₀ afterL w).trans
      (congrArg (twist j) ((congrArg afterL hC₀).trans hL₁))
  have hLI : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLI (fL.linear w)=twist (j+1) (put v) := by
    change put ((twist (j+1) carry₁) (raw₀ w))=_
    exact (totalLeftInteriorSquare_twistRead21 (j+1) carry₁ put (raw₀ w)).trans
      (congrArg (fun x => twist (j+1) (put x)) ((congrArg carry₁ hL₀).trans hC₁))
  change nativeKellerMixedBarExteriorTotalFaceRead21 F a b fIL (fI.linear w)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLI (fL.linear w)=0
  calc
    _ = twist j (put v)+twist (j+1) (put v) := congrArg₂ (fun x y => x+y) hIL hLI
    _ = _ := by rw [twist_succ,add_neg_cancel]

#print axioms nativeKellerMixedBarExteriorTotalLeftInteriorD_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
