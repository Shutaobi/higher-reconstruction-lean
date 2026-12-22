import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftAUnaryRoster21

/-! The actual A-unary list and both left exterior unary entries
satisfy the left-extra cancellation. The inherited list uses the
same tail-map naturality, with phase minus one. Its head is the
strict inserted unary and cancels against H_L after the old left
exterior unary. The new exterior identity is closed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalLeftAUnary_tensorPhase21 {O : Type*} {A : Type*} {A' : Type*} {W : Type*} {R : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
    [AddCommGroup W] [Module k W] [AddCommGroup R] [Module k R]
    (d : ℤ) (o : O →ₗ[k] O) (f : A →ₗ[k] A') (w : W →ₗ[k] W) (r : R →ₗ[k] R) :
    TensorProduct.map o (TensorProduct.map (TensorProduct.map (twist d f) w) r) =
      twist d (TensorProduct.map o (TensorProduct.map (TensorProduct.map f w) r)) := by
  rw [nativeKellerBarTensorMap_twistLeft21 d f w,
    nativeKellerBarTensorMap_twistLeft21 d (TensorProduct.map f w) r,
    nativeKellerBarTensorMap_twistRight21 d o (TensorProduct.map (TensorProduct.map f w) r)]

private theorem totalLeftAUnary_term21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j r : ℤ) (A : NativeKellerBarSideFace21 L I.aPrefix) :
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let J := (nativeKellerMixedInternalFaceFromA21 F I A).target
    let B := nativeKellerBarSideFaceTwist21 L (-1) (nativeKellerBarSideFacePrepend21 L (z:=a) j A)
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let d₀ := nativeKellerMixedBarExteriorAFace21 F a b I j r A
    let d₁ := nativeKellerMixedBarExteriorAFace21 F a b I' 0 r B
    d₁.comp s= -(s'.comp d₀) := by
  intro I' J B s s' d₀ d₁
  let J' := nativeGraphKellerIndexPrepend21 a j J
  let eA : (L.hom a₁ a).X j →ₗ[k] (L.hom a₁ a).X j := LinearMap.id
  let eO : (L.hom a a).X 0 →ₗ[k] (L.hom a a).X 0 := LinearMap.id
  let W := NativeKellerMixedBarMiddleRight21 F I
  let eW : W →ₗ[k] W := LinearMap.id
  let eR : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r := LinearMap.id
  let f := TensorProduct.map eA A.linear
  let g := nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0 f eW eR
  have hPhase : d₁=twist (-1) g :=
    totalLeftAUnary_tensorPhase21 (-1) eO f eW eR
  have hNeg : twist (-1) g= -g := by
    simp only [twist,if_neg (show (-1 : ℤ)%2≠0 by decide)]
  have hTail : g.comp s=s'.comp d₀ :=
    nativeKellerMixedBarExteriorTailMap_extra21 F a b I J j A.linear eW eR
  calc
    _ = (-g).comp s := congrArg (fun f => f.comp s) (hPhase.trans hNeg)
    _ = -(g.comp s) := by
      apply LinearMap.ext
      intro x
      rfl
    _ = _ := congrArg Neg.neg hTail

theorem nativeKellerMixedBarExteriorTotalLeftAUnarySum_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    ((nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b (n-1) iH).map evalAfter).sum+
      ((nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b n i).map evalBefore).sum =
    evalAfter (nativeKellerMixedBarExteriorTotalLeftInsertedUnary21 F a b n i) := by
  intro iH s evalAfter evalBefore
  let I := i.inner
  let j := i.leftDegree
  let r := i.rightDegree
  let head := nativeKellerMixedBarExteriorTotalLeftInsertedUnary21 F a b n i
  let old := fun A : NativeKellerBarSideFace21 L I.aPrefix =>
    nativeKellerMixedBarExteriorTotalAFacePhase21 F a b n i A
  let step := fun A : NativeKellerBarSideFace21 L I.aPrefix =>
    nativeKellerBarSideFaceTwist21 L (-1) (nativeKellerBarSideFacePrepend21 L (z:=a) j A)
  let new := fun A : NativeKellerBarSideFace21 L I.aPrefix =>
    nativeKellerMixedBarExteriorTotalAFacePhase21 F a b (n-1) iH (step A)
  let g₀ := fun A => evalBefore (old A)
  let g₁ := fun A => evalAfter (new A)
  have hTerm (A : NativeKellerBarSideFace21 L I.aPrefix) : g₁ A= -(g₀ A) := by
    let J := (nativeKellerMixedInternalFaceFromA21 F I A).target
    let J' := nativeGraphKellerIndexPrepend21 a j J
    let read := nativeKellerMixedBarExteriorTotalRead21 F a b n J' 0 r
    let d₀ := nativeKellerMixedBarExteriorAFace21 F a b I j r A
    let d₁ := nativeKellerMixedBarExteriorAFace21 F a b iH.inner 0 r (step A)
    let y := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r (d₀ x)
    have e : d₁ (s x)= -y := LinearMap.congr_fun (totalLeftAUnary_term21 F a b I j r A) x
    exact (congrArg read e).trans (map_neg read y)
  have hSum (ls : List (NativeKellerBarSideFace21 L I.aPrefix)) :
      (ls.map g₁).sum= -((ls.map g₀).sum) := by
    induction ls with
    | nil => simp only [List.map_nil,List.sum_nil,neg_zero]
    | cons A ls ih =>
      change g₁ A+(ls.map g₁).sum= -(g₀ A+(ls.map g₀).sum)
      calc
        _ = -g₀ A + -(ls.map g₀).sum := congrArg₂ (fun x y => x+y) (hTerm A) ih
        _ = -(ls.map g₀).sum + -g₀ A := add_comm _ _
        _ = _ := (neg_add_rev _ _).symm
  let ls := nativeKellerBarSideUnaryFaces21 L I.aPrefix j
  rw [nativeKellerMixedBarExteriorTotalLeftInsertedUnary_roster21 F a b n i,
    ← nativeKellerMixedBarExteriorTotalAUnaryFaces_phase21 F a b n i]
  simp only [List.map_cons,List.sum_cons,List.map_map]
  change evalAfter head+(ls.map g₁).sum+(ls.map g₀).sum=evalAfter head
  rw [hSum,add_assoc,neg_add_cancel,add_zero]

theorem nativeKellerMixedBarExteriorTotalLeftVerticalSector_extra21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    let iH := nativeKellerMixedBarExteriorLeftExtraIndex21 a i
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b i.inner i.leftDegree i.rightDegree
    let evalAfter := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b (n-1) iH =>
      nativeKellerMixedBarExteriorTotalRead21 F a b n f.target.inner f.target.leftDegree f.target.rightDegree
        (f.linear (s x))
    let evalBefore := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
      let K := f.target
      let K' := nativeKellerMixedBarExteriorLeftExtraIndex21 a K
      nativeKellerMixedBarExteriorTotalRead21 F a b n K'.inner K'.leftDegree K'.rightDegree
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K.inner K.leftDegree K.rightDegree (f.linear x))
    (evalAfter (nativeKellerMixedBarExteriorTotalLeftD21 F a b (n-1) iH)+
      ((nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b (n-1) iH).map evalAfter).sum)+
    (evalBefore (nativeKellerMixedBarExteriorTotalLeftD21 F a b n i)+
      ((nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b n i).map evalBefore).sum)=0 := by
  intro iH s evalAfter evalBefore
  let f₀ := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
  let f₁ := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n-1) iH
  let fU := nativeKellerMixedBarExteriorTotalLeftInsertedUnary21 F a b n i
  let c₁ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n-1)+1=n from by omega)
  let c₂ := nativeKellerMixedBarExteriorTotalGradeCast21 F a b (show (n+1)-1=n from by omega)
  have hZero : evalAfter f₁=0 := by
    have h : f₁.linear (s x)=0 := LinearMap.congr_fun
      (nativeKellerMixedBarExteriorLeftNewOutsideD_extra_zero21 F a b i.inner i.leftDegree i.rightDegree) x
    change nativeKellerMixedBarExteriorTotalRead21 F a b n f₁.target.inner f₁.target.leftDegree f₁.target.rightDegree
      (f₁.linear (s x))=0
    rw [h,map_zero]
  have hU : c₁ (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fU (s x))=evalAfter fU :=
    nativeKellerMixedBarExteriorTotalGradeCast_put_read21 F a b
      (show (n-1)+1=n from by omega) fU.target (fU.linear (s x))
  have hD : c₂ (nativeKellerMixedBarExteriorTotalLeftExtra21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b f₀ x))=evalBefore f₀ :=
    (congrArg c₂ (nativeKellerMixedBarExteriorTotalLeftExtra_put21 F a b (n+1) f₀.target (f₀.linear x))).trans
      (nativeKellerMixedBarExteriorTotalGradeCast_put_read21 F a b (show (n+1)-1=n from by omega)
        (nativeKellerMixedBarExteriorLeftExtraIndex21 a f₀.target)
        (nativeKellerMixedBarExteriorLeftExtra21 F a b f₀.target.inner f₀.target.leftDegree f₀.target.rightDegree (f₀.linear x)))
  have hPair : evalAfter fU+evalBefore f₀=0 :=
    (congrArg₂ (fun x y => x+y) hU.symm hD.symm).trans
      (nativeKellerMixedBarExteriorTotalLeftInsertedUnary_extra21 F a b n i x)
  let u₁ := ((nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b (n-1) iH).map evalAfter).sum
  let u₀ := ((nativeKellerMixedBarExteriorTotalAUnaryFaces21 F a b n i).map evalBefore).sum
  have hSum : u₁+u₀=evalAfter fU := nativeKellerMixedBarExteriorTotalLeftAUnarySum_extra21 F a b n i x
  change (evalAfter f₁+u₁)+(evalBefore f₀+u₀)=0
  calc
    _ = evalAfter f₁+(u₁+u₀)+evalBefore f₀ := by ac_rfl
    _ = _ := by rw [hZero,zero_add,hSum,hPair]

#print axioms nativeKellerMixedBarExteriorTotalLeftAUnarySum_extra21
#print axioms nativeKellerMixedBarExteriorTotalLeftVerticalSector_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
