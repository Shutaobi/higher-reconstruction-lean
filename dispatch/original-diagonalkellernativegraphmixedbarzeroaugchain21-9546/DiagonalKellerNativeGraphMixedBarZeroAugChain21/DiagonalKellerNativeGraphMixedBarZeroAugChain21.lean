import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroD21

/-! The original free arity-zero augmentation is a chain map for
the actual three-slot tensor differential. This is independent of
any section, positive-arity resolution, or localized roof. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem zeroAugMapThree21 {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (f : U →ₗ[k] V)
    (p q : ℤ) (x y z : U) (x' y' z' : V)
    (hx : f x=x') (hy : f y=y') (hz : f z=z') :
    f (x+twist p y+twist q z)=x'+twist p y'+twist q z' := by
  simp only [map_add,twist_map,hx,hy,hz]

private theorem zeroAugNestSigns21 {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (f : U →ₗ[k] V)
    (p q : ℤ) (x y : U) :
    twist p (f (x+twist q y))=twist p (f x)+twist (p+q) (f y) := by
  rw [map_add,twist_map,DiagonalRight.twist_sum]
  by_cases hp : p%2=0
  · simp only [twist,if_pos hp]
  · simp only [twist,if_neg hp,neg_add_rev]
    exact add_comm _ _

theorem nativeKellerMixedBarZeroAugD_pure21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (uA : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (uB : (M.hom b i.cutB).X i.rightDegree) :
    nativeKellerMixedBarZeroAug21 F a b (n+1)
        (nativeKellerMixedBarZeroD21 F a b n (nativeKellerMixedBarZeroPure21 F a b n i uA x uB)) =
      (M.hom b (F.obj a)).d n (nativeKellerMixedBarZeroAug21 F a b n
        (nativeKellerMixedBarZeroPure21 F a b n i uA x uB)) := by
  let X := (M.hom b (F.obj i.cutA)).X (i.innerDegree+1)
  let Y := (M.hom b (F.obj a)).X (n+1)
  let dA := (L.hom i.cutA a).d i.leftDegree uA
  let dX := (M.hom i.cutB (F.obj i.cutA)).d i.middleDegree x
  let dB := (M.hom b i.cutB).d i.rightDegree uB
  let y₀ := times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl i.cutA) i.inner_eq x uB
  let y₁ : X := times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl i.cutA)
    i.raiseMiddle.inner_eq dX uB
  let y₂ : X := times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl i.cutA)
    i.raiseRight.inner_eq x dB
  let zL : Y := times F (A:=Sum.inr b) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
    i.raiseLeft.outer_eq dA y₀
  let post : X →ₗ[k] Y := times F (A:=Sum.inr b) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
    i.raiseMiddle.outer_eq uA
  let vL := nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseLeft dA x uB
  let vM := nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseMiddle uA dX uB
  let vR := nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseRight uA x dB
  let aug := nativeKellerMixedBarZeroAug21 F a b (n+1)
  have hL : aug vL=zL :=
    nativeKellerMixedBarZeroAug_pure21 F a b (n+1) i.raiseLeft dA x uB
  have hM : aug vM=post y₁ :=
    nativeKellerMixedBarZeroAug_pure21 F a b (n+1) i.raiseMiddle uA dX uB
  have hR : aug vR=post y₂ :=
    nativeKellerMixedBarZeroAug_pure21 F a b (n+1) i.raiseRight uA x dB
  have hInner : (M.hom b (F.obj i.cutA)).d i.innerDegree y₀ =
      y₁+twist i.middleDegree y₂ :=
    Table.Graph.differential F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl i.cutA)
      i.inner_eq x uB
  have hOuter : (M.hom b (F.obj a)).d n (nativeKellerMixedBarZeroAug21 F a b n
        (nativeKellerMixedBarZeroPure21 F a b n i uA x uB)) =
      zL+twist i.leftDegree (post ((M.hom b (F.obj i.cutA)).d i.innerDegree y₀)) :=
    (congrArg ((M.hom b (F.obj a)).d n)
      (nativeKellerMixedBarZeroAug_pure21 F a b n i uA x uB)).trans
      (Table.Graph.differential F (A:=Sum.inr b) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
        i.outer_eq uA y₀)
  calc
    _ = zL+twist i.leftDegree (post y₁)+twist (i.leftDegree+i.middleDegree) (post y₂) :=
      (congrArg aug (nativeKellerMixedBarZeroD_pure21 F a b n i uA x uB)).trans
        (zeroAugMapThree21 aug i.leftDegree (i.leftDegree+i.middleDegree)
          vL vM vR zL (post y₁) (post y₂) hL hM hR)
    _ = zL+twist i.leftDegree (post (y₁+twist i.middleDegree y₂)) :=
      (add_assoc _ _ _).trans
        (congrArg (fun z : Y => zL+z) (zeroAugNestSigns21 post i.leftDegree i.middleDegree y₁ y₂).symm)
    _ = _ := (congrArg (fun z : X => zL+twist i.leftDegree (post z)) hInner.symm).trans hOuter.symm

theorem nativeKellerMixedBarZeroAugD_comp21 (n : ℤ) :
    (nativeKellerMixedBarZeroAug21 F a b (n+1)).comp (nativeKellerMixedBarZeroD21 F a b n) =
      ((M.hom b (F.obj a)).d n).comp (nativeKellerMixedBarZeroAug21 F a b n) := by
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro uA z
  simp only [LinearMap.comp_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero,map_zero]
  | tmul x uB => exact nativeKellerMixedBarZeroAugD_pure21 F a b n i uA x uB
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]

#print axioms nativeKellerMixedBarZeroAugD_pure21
#print axioms nativeKellerMixedBarZeroAugD_comp21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
