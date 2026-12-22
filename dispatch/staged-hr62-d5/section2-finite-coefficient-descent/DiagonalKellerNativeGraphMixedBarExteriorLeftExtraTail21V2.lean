import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21

/-! The original left extra degeneracy does not change the order of
any remaining tensor slots. For a local face acting on those slots,
its preceding suspended degree drops by one. The typed same-cell
naturality and the sign change are separate facts, not a claim that
the entire original vertical roster has already been checked. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

abbrev NativeKellerMixedBarMiddleRight21 {b₀ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₀ a₁) :=
  (M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix

def nativeKellerMixedBarExteriorTailMap21 {b₀ : T} {a₁ : S}
    (I J : NativeGraphKellerIndex21 b₀ a₁) (p : ℤ) {r r' : ℤ}
    (f : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L J.aPrefix)
    (g : NativeKellerMixedBarMiddleRight21 F I →ₗ[k] NativeKellerMixedBarMiddleRight21 F J)
    (h : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r') :
    NativeKellerMixedBarExteriorCell21 F a b I p r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b J p r' :=
  TensorProduct.map (LinearMap.id : (L.hom a₁ a).X p →ₗ[k] (L.hom a₁ a).X p)
    (TensorProduct.map (TensorProduct.map f g) h)

theorem nativeKellerMixedBarExteriorTailMap_pure21 {b₀ : T} {a₁ : S}
    (I J : NativeGraphKellerIndex21 b₀ a₁) (p : ℤ) {r r' : ℤ}
    (f : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L J.aPrefix)
    (g : NativeKellerMixedBarMiddleRight21 F I →ₗ[k] NativeKellerMixedBarMiddleRight21 F J)
    (h : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r')
    (u : (L.hom a₁ a).X p) (x : nativeHochTensor31 L I.aPrefix)
    (z : NativeKellerMixedBarMiddleRight21 F I) (y : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorTailMap21 F a b I J p f g h
        (u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)) =
      u ⊗ₜ[k] ((f x ⊗ₜ[k] g z) ⊗ₜ[k] h y) := by
  simp only [nativeKellerMixedBarExteriorTailMap21,TensorProduct.map_tmul,LinearMap.id_apply]

theorem nativeKellerMixedBarExteriorTailMap_extra21 {b₀ : T} {a₁ : S}
    (I J : NativeGraphKellerIndex21 b₀ a₁) (p : ℤ) {r r' : ℤ}
    (f : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L J.aPrefix)
    (g : NativeKellerMixedBarMiddleRight21 F I →ₗ[k] NativeKellerMixedBarMiddleRight21 F J)
    (h : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r') :
    (nativeKellerMixedBarExteriorTailMap21 F a b
        (nativeGraphKellerIndexPrepend21 a p I) (nativeGraphKellerIndexPrepend21 a p J) 0
        (TensorProduct.map (LinearMap.id : (L.hom a₁ a).X p →ₗ[k] (L.hom a₁ a).X p) f) g h).comp
      (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r) =
    (nativeKellerMixedBarExteriorLeftExtra21 F a b J p r').comp
      (nativeKellerMixedBarExteriorTailMap21 F a b I J p f g h) := by
  let I' := nativeGraphKellerIndexPrepend21 a p I
  let J' := nativeGraphKellerIndexPrepend21 a p J
  let idU : (L.hom a₁ a).X p →ₗ[k] (L.hom a₁ a).X p := LinearMap.id
  let f' : nativeHochTensor31 L I'.aPrefix →ₗ[k] nativeHochTensor31 L J'.aPrefix :=
    TensorProduct.map idU f
  let g₀ := nativeKellerMixedBarExteriorTailMap21 F a b I J p f g h
  let g₁ := nativeKellerMixedBarExteriorTailMap21 F a b I' J' 0 f' g h
  let s₀ := nativeKellerMixedBarExteriorLeftExtra21 F a b I p r
  let s₁ := nativeKellerMixedBarExteriorLeftExtra21 F a b J p r'
  let lhs := g₁.comp s₀
  let rhs := s₁.comp g₀
  change lhs=rhs
  apply TensorProduct.ext'
  intro u t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w y =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      have hf : f' (u ⊗ₜ[k] x)=u ⊗ₜ[k] f x := TensorProduct.map_tmul idU f u x
      let pack (v : nativeHochTensor31 L J'.aPrefix) :
          NativeKellerMixedBarExteriorCell21 F a b J' 0 r' :=
        L.id a ⊗ₜ[k] ((v ⊗ₜ[k] g z) ⊗ₜ[k] h y)
      let q := u ⊗ₜ[k] ((x ⊗ₜ[k] z) ⊗ₜ[k] y)
      change g₁ (s₀ q)=s₁ (g₀ q)
      calc
        _ = g₁ (L.id a ⊗ₜ[k] (((u ⊗ₜ[k] x) ⊗ₜ[k] z) ⊗ₜ[k] y)) :=
          congrArg g₁ (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I p r u x z y)
        _ = pack (f' (u ⊗ₜ[k] x)) :=
          nativeKellerMixedBarExteriorTailMap_pure21 F a b I' J' 0 f' g h (L.id a) (u ⊗ₜ[k] x) z y
        _ = pack (u ⊗ₜ[k] f x) := congrArg pack hf
        _ = _ := ((congrArg s₁ (nativeKellerMixedBarExteriorTailMap_pure21 F a b I J p f g h u x z y)).trans
          (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b J p r' u (f x) (g z) (h y))).symm
    | add w w' hw hw' =>
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
      exact (map_add lhs _ _).trans ((congrArg₂ (· + ·) hw hw').trans (map_add rhs _ _).symm)
  | add t t' ht ht' =>
    rw [TensorProduct.tmul_add]
    exact (map_add lhs _ _).trans ((congrArg₂ (· + ·) ht ht').trans (map_add rhs _ _).symm)

private theorem nativeKellerMixedBarTailTwist_apply21 {U V : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (e : ℤ) (f : U →ₗ[k] V) (x : U) : (twist e f) x=twist e (f x) := by
  by_cases h : e%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

theorem nativeKellerMixedBarExteriorTailMap_signedExtra21 {b₀ : T} {a₁ : S}
    (I J : NativeGraphKellerIndex21 b₀ a₁) (p d : ℤ) {r r' : ℤ}
    (f : nativeHochTensor31 L I.aPrefix →ₗ[k] nativeHochTensor31 L J.aPrefix)
    (g : NativeKellerMixedBarMiddleRight21 F I →ₗ[k] NativeKellerMixedBarMiddleRight21 F J)
    (h : (M.hom b b₀).X r →ₗ[k] (M.hom b b₀).X r') :
    (twist ((p-1)+d) (nativeKellerMixedBarExteriorTailMap21 F a b
        (nativeGraphKellerIndexPrepend21 a p I) (nativeGraphKellerIndexPrepend21 a p J) 0
        (TensorProduct.map (LinearMap.id : (L.hom a₁ a).X p →ₗ[k] (L.hom a₁ a).X p) f) g h)).comp
      (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r) =
    -((nativeKellerMixedBarExteriorLeftExtra21 F a b J p r').comp
      (twist (p+d) (nativeKellerMixedBarExteriorTailMap21 F a b I J p f g h))) := by
  let g₀ := nativeKellerMixedBarExteriorTailMap21 F a b I J p f g h
  let g₁ := nativeKellerMixedBarExteriorTailMap21 F a b
    (nativeGraphKellerIndexPrepend21 a p I) (nativeGraphKellerIndexPrepend21 a p J) 0
    (TensorProduct.map (LinearMap.id : (L.hom a₁ a).X p →ₗ[k] (L.hom a₁ a).X p) f) g h
  let s₀ := nativeKellerMixedBarExteriorLeftExtra21 F a b I p r
  let s₁ := nativeKellerMixedBarExteriorLeftExtra21 F a b J p r'
  have hc : g₁.comp s₀=s₁.comp g₀ := nativeKellerMixedBarExteriorTailMap_extra21 F a b I J p f g h
  apply LinearMap.ext
  intro z
  change (twist ((p-1)+d) g₁) (s₀ z)=-(s₁ ((twist (p+d) g₀) z))
  have e : ((p-1)+d)+1=p+d := by omega
  calc
    _ = twist ((p-1)+d) (g₁ (s₀ z)) := nativeKellerMixedBarTailTwist_apply21 _ _ _
    _ = twist ((p-1)+d) (s₁ (g₀ z)) := congrArg (twist ((p-1)+d)) (LinearMap.congr_fun hc z)
    _ = -twist (((p-1)+d)+1) (s₁ (g₀ z)) := by rw [twist_succ,neg_neg]
    _ = -twist (p+d) (s₁ (g₀ z)) := congrArg (fun q : ℤ => -twist q (s₁ (g₀ z))) e
    _ = -(s₁ (twist (p+d) (g₀ z))) := congrArg Neg.neg (twist_map s₁ (p+d) (g₀ z)).symm
    _ = _ := congrArg (fun q => -(s₁ q)) (nativeKellerMixedBarTailTwist_apply21 (p+d) g₀ z).symm

#print axioms nativeKellerMixedBarExteriorTailMap_extra21
#print axioms nativeKellerMixedBarExteriorTailMap_signedExtra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
