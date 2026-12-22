import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftSeamLastUnaryFiber21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalFaces21

/-! On the actual last-A unary, read the sum over its native
left-seam successor list. The indexed A fiber is passed intact
to the reader; the old singleton lemma determines the successor
after the degree has risen. Both exterior slots are fixed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem leftSeamSucc_carry21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (J : NativeKellerMixedInternalFace21 F I) (j r : ℤ)
    (o : (L.hom a₁ a).X j) (q : NativeGraphKellerCellInput21 F I) (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorCarryInside21 F a b I J j r (o ⊗ₜ[k] (q ⊗ₜ[k] y)) =
      o ⊗ₜ[k] ((J.linear q) ⊗ₜ[k] y) := by
  simp only [nativeKellerMixedBarExteriorCarryInside21,TensorProduct.map_tmul,LinearMap.id_apply]

private theorem leftSeamSucc_twice21 {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (j : ℤ) (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z) (x : X) :
    (twist j g) ((twist j f) x)=g (f x) := by
  by_cases h : j%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply,map_neg,neg_neg]

theorem nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (U : NativeKellerMixedInternalFace21 F i.inner) (V : NativeKellerMixedInternalFace21 F U.target)
    (o : (L.hom i.leftEnd a).X i.leftDegree) (q : NativeGraphKellerCellInput21 F i.inner)
    (y : (M.hom b i.rightEnd).X i.rightDegree) :
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let g := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f.target V
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear (o ⊗ₜ[k] (q ⊗ₜ[k] y))) =
      nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) V.target i.leftDegree i.rightDegree
        (o ⊗ₜ[k] ((V.linear (U.linear q)) ⊗ₜ[k] y)) := by
  intro f g
  let j := i.leftDegree
  let r := i.rightDegree
  let raw₀ := nativeKellerMixedBarExteriorCarryInside21 F a b i.inner U j r
  let raw₁ := nativeKellerMixedBarExteriorCarryInside21 F a b U.target V j r
  let read := nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) V.target j r
  let x : NativeKellerMixedBarGradedExteriorCell21 F a b n i := o ⊗ₜ[k] (q ⊗ₜ[k] y)
  have hRaw : raw₁ (raw₀ x)=o ⊗ₜ[k] ((V.linear (U.linear q)) ⊗ₜ[k] y) :=
    (congrArg raw₁ (leftSeamSucc_carry21 F a b i.inner U j r o q y)).trans
      (leftSeamSucc_carry21 F a b U.target V j r o (U.linear q) y)
  have hRead : nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x) =
      read ((twist j raw₁) ((twist j raw₀) x)) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalInteriorRead21 F a b (n+1) f.target V) (f.linear x)
  exact hRead.trans (congrArg read ((leftSeamSucc_twice21 j raw₀ raw₁ x).trans hRaw))

private theorem leftSeamSucc_listApply21 {X Y V : Type*}
    [AddCommGroup Y] [Module k Y] [AddCommGroup V] [Module k V]
    (xs : List X) (f : X → Y →ₗ[k] V) (y : Y) :
    ((xs.map f).sum) y=(xs.map (fun x => f x y)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x y+((xs.map f).sum) y=f x y+(xs.map (fun w => f w y)).sum
    exact congrArg (fun v => f x y+v) ih

private theorem leftSeamSucc_negPhaseTwice21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) :
    twist d (-(f (-(twist d x))))= f x := by
  by_cases hd : d%2=0
  · simp only [twist,if_pos hd,map_neg,neg_neg]
  · simp only [twist,if_neg hd,neg_neg]

theorem nativeKellerMixedBarExteriorTotalLastAUnarySeam_successor21 {n : ℤ}
    {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n)
    (o : (L.hom a₂ a).X j) (x : nativeHochTuple31 L vA) (g : (L.hom a₀ a₁).X p)
    (z : (M.hom b₁ (F.obj a₀)).X m) (Y : nativeHochTensor31 M vB) (y : (M.hom b b₀).X r) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,W,m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let H := nativeKellerSideUnaryLast21 L vA a₀ p 0
    let U := nativeKellerMixedInternalFaceFromA21 F I H
    let f := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let readNext := fun V : NativeKellerMixedInternalFace21 F U.target =>
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b
        (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) f.target V)
    let A₀ := nativeHochPureTensor31 (L:=L) W
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) p (.nil a₀)) x (g,PUnit.unit))
    let A := nativeHochPureTensor31 (L:=L) vA x
    let μ := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : (p+1)+m=(p+1)+m)
      (F.push a₀ a₁ (p+1) ((L.hom a₀ a₁).d p g)) z
    let J : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₁,b₁,vA,(p+1)+m,vB⟩
    (((nativeKellerMixedLeftSeamFaces21 F U.target).map readNext).sum)
      (f.linear (o ⊗ₜ[k] ((A₀ ⊗ₜ[k] (z ⊗ₜ[k] Y)) ⊗ₜ[k] y))) =
    nativeKellerMixedBarExteriorTotalRead21 F a b ((n+1)+1) J j r
      (o ⊗ₜ[k] ((A ⊗ₜ[k] (μ ⊗ₜ[k] Y)) ⊗ₜ[k] y)) := by
  intro W I i H U f readNext A₀ A μ J
  let N := (n+1)+1
  let dg := (L.hom a₀ a₁).d p g
  let d := nativeHochDeg31 vA
  let g' := -(twist d dg)
  let W' := nativeHochShapeAppend31 vA (.cons (z:=a₁) (p+1) (.nil a₀))
  let I' : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,W',m,vB⟩
  let A' := nativeHochPureTensor31 (L:=L) W'
    (nativeHochTupleAppend31 vA (.cons (z:=a₁) (p+1) (.nil a₀)) x (g',PUnit.unit))
  let q : NativeGraphKellerCellInput21 F I := A₀ ⊗ₜ[k] (z ⊗ₜ[k] Y)
  let q' : NativeGraphKellerCellInput21 F I' := A' ⊗ₜ[k] (z ⊗ₜ[k] Y)
  let actual := nativeKellerMixedLeftSeamFaces21 F U.target
  let read (Q : Σ s : NativeHochShape31 S a₀ a₂,
      NativeGraphKellerCellInput21 F (⟨a₀,b₁,s,m,vB⟩ : NativeGraphKellerIndex21 b₀ a₂)) :
      NativeKellerMixedBarExteriorTotal21 F a b N :=
    let K : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,Q.1,m,vB⟩
    ((nativeKellerMixedLeftSeamFaces21 F K).map (fun V =>
      nativeKellerMixedBarExteriorTotalRead21 F a b N V.target j r
        (o ⊗ₜ[k] ((V.linear Q.2) ⊗ₜ[k] y)))).sum
  let val := f.linear (o ⊗ₜ[k] (q ⊗ₜ[k] y))
  have hRead : ((actual.map readNext).sum) val=read ⟨H.target,U.linear q⟩ :=
    (leftSeamSucc_listApply21 actual readNext val).trans
      (congrArg List.sum (congrArg (List.map · actual) (funext (fun V =>
        nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i U V o q y))))
  have hTag : read ⟨H.target,U.linear q⟩=read ⟨W',q'⟩ :=
    congrArg read (nativeKellerMixedInternalLastAUnary_fiber21 F vA vB x g z Y)
  let S := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB (p+1) m
  let readS := fun V : NativeKellerMixedInternalFace21 F I' =>
    nativeKellerMixedBarExteriorTotalRead21 F a b N V.target j r (o ⊗ₜ[k] ((V.linear q') ⊗ₜ[k] y))
  have hSingleton : read ⟨W',q'⟩=readS S :=
    (congrArg (fun xs => (xs.map readS).sum) (nativeKellerMixedLeftSeamFaces_append21 F (a₀:=a₀) vA vB (p+1) m)).trans
      (add_zero (readS S))
  let mul := ((M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : (p+1)+m=(p+1)+m)).flip z).comp
    (F.push a₀ a₁ (p+1))
  have hSeam : S.linear q'=A ⊗ₜ[k] (twist d (-(mul g')) ⊗ₜ[k] Y) :=
    nativeKellerMixedInternalLeftSeam_pure21 F vA vB x g' z Y
  let pack := fun w => nativeKellerMixedBarExteriorTotalRead21 F a b N J j r
    (o ⊗ₜ[k] ((A ⊗ₜ[k] (w ⊗ₜ[k] Y)) ⊗ₜ[k] y))
  have hValue : readS S=pack μ :=
    (congrArg (fun w => nativeKellerMixedBarExteriorTotalRead21 F a b N J j r (o ⊗ₜ[k] (w ⊗ₜ[k] y))) hSeam).trans
      (congrArg pack (leftSeamSucc_negPhaseTwice21 d mul dg))
  exact hRead.trans (hTag.trans (hSingleton.trans hValue))

#print axioms nativeKellerMixedBarExteriorTotalInsidePair_pureRead21
#print axioms nativeKellerMixedBarExteriorTotalLastAUnarySeam_successor21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
