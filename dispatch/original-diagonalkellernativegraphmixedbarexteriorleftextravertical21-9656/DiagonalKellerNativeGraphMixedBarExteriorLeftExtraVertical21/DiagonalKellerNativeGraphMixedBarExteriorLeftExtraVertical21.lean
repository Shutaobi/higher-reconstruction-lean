import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaces21

/-! The two affected original vertical slots under left unit insertion.
The old exterior differential becomes the suspended first-head
differential, with its actual minus sign. The newly inserted outside
unit is closed. These are statements only about these two slots. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorLeftOutsideD21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b I p r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b I (p+1) r :=
  let T₀ := NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r
  TensorProduct.map ((L.hom a₁ a).d p) (LinearMap.id : T₀ →ₗ[k] T₀)

theorem nativeKellerMixedBarExteriorLeftOutsideD_pure21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) (u : (L.hom a₁ a).X p)
    (y : NativeGraphKellerCellInput21 F I ⊗[k] (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftOutsideD21 F a b I p r (u ⊗ₜ[k] y) =
      ((L.hom a₁ a).d p u) ⊗ₜ[k] y := by
  simp only [nativeKellerMixedBarExteriorLeftOutsideD21,TensorProduct.map_tmul,LinearMap.id_apply]

def nativeKellerMixedBarExteriorLeftInsertedD21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a p I) 0 r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a (p+1) I) 0 r :=
  let H := (nativeKellerBarSideUnaryHead21 L (x:=I.cutA) (y:=a₁) (z:=a) I.aPrefix 0 p).linear
  let O := (L.hom a a).X 0
  let W := (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix
  let B := (M.hom b b₀).X r
  TensorProduct.map (LinearMap.id : O →ₗ[k] O)
    (TensorProduct.map (TensorProduct.map H (LinearMap.id : W →ₗ[k] W)) (LinearMap.id : B →ₗ[k] B))

theorem nativeKellerMixedBarExteriorLeftInsertedD_pure21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ)
    (o : (L.hom a a).X 0) (u : (L.hom a₁ a).X p)
    (x : nativeHochTensor31 L I.aPrefix)
    (z : (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)
    (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftInsertedD21 F a b I p r
        (o ⊗ₜ[k] (((u ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      o ⊗ₜ[k] (((-((L.hom a₁ a).d p u) ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y) := by
  have hslot : nativeKellerBarSideSlotD21 L 0 p u = -((L.hom a₁ a).d p u) := by
    simpa [twist] using nativeKellerBarSideSlotD_apply21 L 0 u
  let d := nativeKellerBarSideSlotD21 L (a:=a₁) (b:=a) 0 p
  let idX : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L I.aPrefix := LinearMap.id
  have hb : (TensorProduct.map d idX) (u ⊗ₜ[k] x) = d u ⊗ₜ[k] x :=
    TensorProduct.map_tmul d idX u x
  have hu : (TensorProduct.map d idX) (u ⊗ₜ[k] x) = (-((L.hom a₁ a).d p u)) ⊗ₜ[k] x :=
    hb.trans (congrArg (fun t : (L.hom a₁ a).X (p+1) => t ⊗ₜ[k] x) hslot)
  simp only [nativeKellerMixedBarExteriorLeftInsertedD21,nativeKellerBarSideUnaryHead21,
    TensorProduct.map_tmul,LinearMap.id_apply]
  exact congrArg (fun t => o ⊗ₜ[k] ((t ⊗ₜ[k] z) ⊗ₜ[k] y)) hu

private theorem nativeKellerMixedBarExterior_verticalTensorExt21
    {U A W B V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup A] [Module k A]
    [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
    [AddCommGroup V] [Module k V]
    (f g : (U ⊗[k] ((A ⊗[k] W) ⊗[k] B)) →ₗ[k] V)
    (h : ∀ u x z y, f (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      g (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y))) : f=g := by
  apply TensorProduct.ext'
  intro u t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v y =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => exact h u x z y
    | add v w hv hw => simp [TensorProduct.add_tmul,TensorProduct.tmul_add,hv,hw]
  | add t t' ht ht' => simp [TensorProduct.tmul_add,ht,ht']

theorem nativeKellerMixedBarExteriorLeftInsertedD_extra21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    (nativeKellerMixedBarExteriorLeftInsertedD21 F a b I p r).comp
        (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r) =
      -((nativeKellerMixedBarExteriorLeftExtra21 F a b I (p+1) r).comp
        (nativeKellerMixedBarExteriorLeftOutsideD21 F a b I p r)) := by
  apply nativeKellerMixedBarExterior_verticalTensorExt21
  intro u x z y
  let h := nativeKellerMixedBarExteriorLeftInsertedD21 F a b I p r
  let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I p r
  let s' := nativeKellerMixedBarExteriorLeftExtra21 F a b I (p+1) r
  let d := nativeKellerMixedBarExteriorLeftOutsideD21 F a b I p r
  let t := u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)
  let dx := (L.hom a₁ a).d p u
  let pack (v : (L.hom a₁ a).X (p+1)) :
      NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a (p+1) I) 0 r :=
    (L.id a) ⊗ₜ[k] (((v ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)
  have hL : h (s t)=pack (-dx) :=
    (congrArg h (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I p r u x z y)).trans
      (nativeKellerMixedBarExteriorLeftInsertedD_pure21 F a b I p r (L.id a) u x z y)
  have hR : s' (d t)=pack dx :=
    (congrArg s' (nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b I p r u
      ((x ⊗ₜ[k] z) ⊗ₜ[k] y))).trans
        (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I (p+1) r dx x z y)
  change h (s t)=-(s' (d t))
  calc
    _ = pack (-dx) := hL
    _ = -(pack dx) := by simp only [pack,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
    _ = _ := congrArg Neg.neg hR.symm

theorem nativeKellerMixedBarExteriorLeftNewOutsideD_extra_zero21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ) :
    (nativeKellerMixedBarExteriorLeftOutsideD21 F a b (nativeGraphKellerIndexPrepend21 a p I) 0 r).comp
        (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r)=0 := by
  apply nativeKellerMixedBarExterior_verticalTensorExt21
  intro u x z y
  let J := nativeGraphKellerIndexPrepend21 a p I
  let d := nativeKellerMixedBarExteriorLeftOutsideD21 F a b J 0 r
  let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I p r
  change d (s (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)))=0
  exact (congrArg d (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I p r u x z y)).trans
    ((nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b J 0 r (L.id a)
      (((u ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)).trans (by rw [L.closed,TensorProduct.zero_tmul]))

#print axioms nativeKellerMixedBarExteriorLeftInsertedD_extra21
#print axioms nativeKellerMixedBarExteriorLeftNewOutsideD_extra_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
