import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOuterModule21

/-! The external-left phase on the original ordered native side rows.
An offset e before an old phase d is exactly a single twist e on the
linear map at that site. Targets, degrees, order, and multiplicities
are the same. This applies to both edge merges and unary differentials. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem nativeKellerBarTensorMap_twistLeft21 {A A' B B' : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
    [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']
    (e : ℤ) (f : A →ₗ[k] A') (g : B →ₗ[k] B') :
    TensorProduct.map (twist e f) g = twist e (TensorProduct.map f g) := by
  by_cases h : e%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h]
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul,LinearMap.neg_apply,TensorProduct.neg_tmul]

theorem nativeKellerBarTensorMap_twistRight21 {A A' B B' : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
    [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']
    (e : ℤ) (f : A →ₗ[k] A') (g : B →ₗ[k] B') :
    TensorProduct.map f (twist e g) = twist e (TensorProduct.map f g) := by
  by_cases h : e%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h]
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul,LinearMap.neg_apply,TensorProduct.tmul_neg]

private theorem nativeKellerBarTwist_comp21 {A B C : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] (e : ℤ) (f : B →ₗ[k] C) (g : A →ₗ[k] B) :
    (twist e f).comp g = twist e (f.comp g) := by
  by_cases h : e%2=0
  · simp only [twist,if_pos h]
  · apply LinearMap.ext
    intro x
    simp only [twist,if_neg h,LinearMap.comp_apply,LinearMap.neg_apply]

private theorem nativeKellerBarTwist_neg21 {V : Type*} [AddCommGroup V] (e : ℤ) (x : V) :
    twist e (-x) = -twist e x := by
  unfold twist
  split <;> rfl

def nativeKellerBarSideFaceTwist21 (N : Table.{u,max u v,w} k S) {x y : S}
    {s : NativeHochShape31 S x y} (e : ℤ) (f : NativeKellerBarSideFace21 N s) :
    NativeKellerBarSideFace21 N s :=
  ⟨f.target,f.rises,twist e f.linear⟩

private theorem nativeKellerBarSideFaceTwist_sameTarget21 (N : Table.{u,max u v,w} k S) {x y : S}
    {s t : NativeHochShape31 S x y}
    {r r' : nativeHochDeg31 t=nativeHochDeg31 s+1}
    {f g : nativeHochTensor31 N s →ₗ[k] nativeHochTensor31 N t} (h : f=g) :
    (⟨t,r,f⟩ : NativeKellerBarSideFace21 N s) = ⟨t,r',g⟩ := by
  cases h
  rfl

theorem nativeKellerBarSideFacePrepend_twist21 (N : Table.{u,max u v,w} k S) {x y z : S}
    {s : NativeHochShape31 S x y} (e p : ℤ) (f : NativeKellerBarSideFace21 N s) :
    nativeKellerBarSideFacePrepend21 N (z:=z) p (nativeKellerBarSideFaceTwist21 N e f) =
      nativeKellerBarSideFaceTwist21 N e (nativeKellerBarSideFacePrepend21 N (z:=z) p f) :=
  nativeKellerBarSideFaceTwist_sameTarget21 N
    (nativeKellerBarTensorMap_twistRight21 e (LinearMap.id : (N.hom y z).X p →ₗ[k] (N.hom y z).X p) f.linear)

private theorem nativeKellerBarSideMergeHead_addPhase21 (N : Table.{u,max u v,w} k S)
    {x a₀ a₁ a₂ : S} (s : NativeHochShape31 S x a₀) (e d p q : ℤ) :
    nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s (e+d) p q =
      nativeKellerBarSideFaceTwist21 N e (nativeKellerBarSideMergeHead21 N (a₁:=a₁) (a₂:=a₂) s d p q) := by
  let B := nativeHochTensor31 N s
  let idB : B →ₗ[k] B := LinearMap.id
  let E := (TensorProduct.assoc k ((N.hom a₁ a₂).X p) ((N.hom a₀ a₁).X q) B).symm.toLinearMap
  let m := nativeKellerBarSlotMerge21 N (a₀:=a₀) (a₁:=a₁) (a₂:=a₂) d p q
  let m' := nativeKellerBarSlotMerge21 N (a₀:=a₀) (a₁:=a₁) (a₂:=a₂) (e+d) p q
  let μ := TensorProduct.lift (N.m (a:=a₀) (b:=a₁) (c:=a₂) (rfl : p+q=p+q))
  have hm : m'=twist e m := by
    change twist (e+d+(p-1)) μ=twist e (twist (d+(p-1)) μ)
    rw [add_assoc e d (p-1)]
    exact DiagonalRight.twist_sum e (d+(p-1)) μ
  have h : (TensorProduct.map m' idB).comp E = twist e ((TensorProduct.map m idB).comp E) := by
    calc
      _ = (TensorProduct.map (twist e m) idB).comp E :=
        congrArg (fun f => (TensorProduct.map f idB).comp E) hm
      _ = (twist e (TensorProduct.map m idB)).comp E :=
        congrArg (fun f => f.comp E) (nativeKellerBarTensorMap_twistLeft21 e m idB)
      _ = _ := nativeKellerBarTwist_comp21 e _ E
  exact nativeKellerBarSideFaceTwist_sameTarget21 N h

theorem nativeKellerSidePairFace_addPhase21 (N : Table.{u,max u v,w} k S) {x y : S}
    {s : NativeHochShape31 S x y} (J : NativeKellerSidePairSite21 s) (e : ℤ) : ∀ d : ℤ,
    nativeKellerSidePairFace21 N J (e+d) =
      nativeKellerBarSideFaceTwist21 N e (nativeKellerSidePairFace21 N J d) := by
  induction J with
  | head s p q =>
    intro d
    exact nativeKellerBarSideMergeHead_addPhase21 N s e d p q
  | @tail y z s p J ih =>
    intro d
    change nativeKellerBarSideFacePrepend21 N (z:=z) p (nativeKellerSidePairFace21 N J (e+d+(p-1))) =
      nativeKellerBarSideFaceTwist21 N e
        (nativeKellerBarSideFacePrepend21 N (z:=z) p (nativeKellerSidePairFace21 N J (d+(p-1))))
    rw [add_assoc e d (p-1),ih (d+(p-1))]
    exact nativeKellerBarSideFacePrepend_twist21 N e p (nativeKellerSidePairFace21 N J (d+(p-1)))

theorem nativeKellerBarSideMergeFaces_addPhase21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) (e d : ℤ) :
    nativeKellerBarSideMergeFaces21 N s (e+d) =
      (nativeKellerBarSideMergeFaces21 N s d).map (nativeKellerBarSideFaceTwist21 N e) := by
  rw [← nativeKellerSidePairSites_faces21 N s (e+d), ← nativeKellerSidePairSites_faces21 N s d,List.map_map]
  exact congrArg (fun f => (nativeKellerSidePairSites21 s).map f)
    (funext (fun J => nativeKellerSidePairFace_addPhase21 N J e d))

private theorem nativeKellerBarSideSlotD_negTwist21 (N : Table.{u,max u v,w} k S) {x y : S}
    (d p : ℤ) :
    nativeKellerBarSideSlotD21 N (a:=x) (b:=y) d p = -(twist d ((N.hom x y).d p)) := by
  by_cases h : d%2=0
  · simp only [nativeKellerBarSideSlotD21,twist,if_pos h]
  · simp only [nativeKellerBarSideSlotD21,twist,if_neg h,neg_neg]

private theorem nativeKellerBarSideUnaryHead_addPhase21 (N : Table.{u,max u v,w} k S)
    {x y z : S} (s : NativeHochShape31 S x y) (e d p : ℤ) :
    nativeKellerBarSideUnaryHead21 N (z:=z) s (e+d) p =
      nativeKellerBarSideFaceTwist21 N e (nativeKellerBarSideUnaryHead21 N (z:=z) s d p) := by
  let idB : nativeHochTensor31 N s →ₗ[k] nativeHochTensor31 N s := LinearMap.id
  let m := nativeKellerBarSideSlotD21 N (a:=y) (b:=z) d p
  let m' := nativeKellerBarSideSlotD21 N (a:=y) (b:=z) (e+d) p
  let δ := (N.hom y z).d p
  have hd : m'=twist e m := by
    calc
      _ = -(twist (e+d) δ) := nativeKellerBarSideSlotD_negTwist21 N (e+d) p
      _ = -(twist e (twist d δ)) := congrArg Neg.neg (DiagonalRight.twist_sum e d δ)
      _ = twist e (-(twist d δ)) := (nativeKellerBarTwist_neg21 e (twist d δ)).symm
      _ = _ := congrArg (twist e) (nativeKellerBarSideSlotD_negTwist21 N (x:=y) (y:=z) d p).symm
  have h : TensorProduct.map m' idB = twist e (TensorProduct.map m idB) :=
    (congrArg (fun f => TensorProduct.map f idB) hd).trans (nativeKellerBarTensorMap_twistLeft21 e m idB)
  exact nativeKellerBarSideFaceTwist_sameTarget21 N h

theorem nativeKellerBarSideUnaryFaces_addPhase21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) (e : ℤ) : ∀ d : ℤ,
    nativeKellerBarSideUnaryFaces21 N s (e+d) =
      (nativeKellerBarSideUnaryFaces21 N s d).map (nativeKellerBarSideFaceTwist21 N e) := by
  induction s with
  | nil =>
    intro d
    rfl
  | @cons y z p s ih =>
    intro d
    rw [nativeKellerBarSideUnaryFaces_cons21 N (z:=z) s (e+d) p,
      nativeKellerBarSideUnaryFaces_cons21 N (z:=z) s d p,
      nativeKellerBarSideUnaryHead_addPhase21,add_assoc e d (p-1),ih (d+(p-1))]
    simp only [List.map_cons,List.map_map]
    exact congrArg (fun f => nativeKellerBarSideFaceTwist21 N e (nativeKellerBarSideUnaryHead21 N (z:=z) s d p) ::
      (nativeKellerBarSideUnaryFaces21 N s (d+(p-1))).map f)
      (funext (nativeKellerBarSideFacePrepend_twist21 N (z:=z) e p))

#print axioms nativeKellerBarTensorMap_twistLeft21
#print axioms nativeKellerBarTensorMap_twistRight21
#print axioms nativeKellerSidePairFace_addPhase21
#print axioms nativeKellerBarSideMergeFaces_addPhase21
#print axioms nativeKellerBarSideUnaryFaces_addPhase21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
