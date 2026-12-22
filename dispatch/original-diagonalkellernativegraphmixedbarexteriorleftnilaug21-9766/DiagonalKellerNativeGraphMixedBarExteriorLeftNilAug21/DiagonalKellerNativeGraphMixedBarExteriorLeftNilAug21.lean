import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtra21

/-! Left augmentation at an actually empty old A prefix. The only
factor removed is the original lifted ground-field tensor. The
old exterior A arrow then acts on the original P_F by times F.
The B suffix and the exterior B arrow are unchanged. Its left
section inserts the actual exterior identity and the nil scalar. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

abbrev NativeKellerMixedBarExteriorLeftReduced21 {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (n r : ℤ) :=
  (((M.hom b₁ (F.obj a)).X n) ⊗[k] nativeHochTensor31 M vB) ⊗[k] (M.hom b b₀).X r

private def nativeKellerMixedBarExteriorStripNil21 (V : Type*) [AddCommGroup V] [Module k V] :
    (ULift.{v} k ⊗[k] V) ≃ₗ[k] V :=
  (TensorProduct.congr (show ULift.{v} k ≃ₗ[k] k from ULift.moduleEquiv)
    (LinearEquiv.refl k V)).trans (TensorProduct.lid k V)

private theorem nativeKellerMixedBarExteriorStripNil_pure21 {V : Type*} [AddCommGroup V] [Module k V]
    (x : V) : nativeKellerMixedBarExteriorStripNil21 V (ULift.up.{v} (1 : k) ⊗ₜ[k] x)=x := by
  change (TensorProduct.lid k V)
    (TensorProduct.congr (show ULift.{v} k ≃ₗ[k] k from ULift.moduleEquiv) (LinearEquiv.refl k V)
      (ULift.up.{v} (1 : k) ⊗ₜ[k] x))=x
  rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,TensorProduct.lid_tmul]
  exact one_smul k x

def nativeKellerMixedBarExteriorLeftNilAug21 {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) {j m n : ℤ} (r : ℤ) (h : j+m=n) :
    NativeKellerMixedBarExteriorCell21 F a b (⟨c,b₁,.nil c,m,vB⟩ :
      NativeGraphKellerIndex21 b₀ c) j r →ₗ[k]
        NativeKellerMixedBarExteriorLeftReduced21 F a b vB n r :=
  let O := (L.hom c a).X j
  let P := (M.hom b₁ (F.obj c)).X m
  let B := nativeHochTensor31 M vB
  let R := (M.hom b b₀).X r
  let eR : R →ₗ[k] R := LinearMap.id
  let strip : (ULift.{v} k ⊗[k] (P ⊗[k] B)) ≃ₗ[k] (P ⊗[k] B) :=
    nativeKellerMixedBarExteriorStripNil21 (P ⊗[k] B)
  let μ := TensorProduct.lift (times F (A:=Sum.inr b₁) (B:=Sum.inl c) (C:=Sum.inl a) h)
  let core := (TensorProduct.map μ (LinearMap.id : B →ₗ[k] B)).comp
    (TensorProduct.assoc k O P B).symm.toLinearMap
  (TensorProduct.map core eR).comp
    ((TensorProduct.assoc k O (P ⊗[k] B) R).symm.toLinearMap.comp
      (TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map strip.toLinearMap eR)))

theorem nativeKellerMixedBarExteriorLeftNilAug_pure21 {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) {j m n : ℤ} (r : ℤ) (h : j+m=n)
    (o : (L.hom c a).X j) (z : (M.hom b₁ (F.obj c)).X m)
    (y : nativeHochTensor31 M vB) (e : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftNilAug21 F a b vB r h
      (o ⊗ₜ[k] ((nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e)) =
      (times F (A:=Sum.inr b₁) (B:=Sum.inl c) (C:=Sum.inl a) h o z ⊗ₜ[k] y) ⊗ₜ[k] e := by
  let O := (L.hom c a).X j
  let P := (M.hom b₁ (F.obj c)).X m
  let B := nativeHochTensor31 M vB
  let R := (M.hom b b₀).X r
  let eO : O →ₗ[k] O := LinearMap.id
  let eB : B →ₗ[k] B := LinearMap.id
  let eR : R →ₗ[k] R := LinearMap.id
  let strip : (ULift.{v} k ⊗[k] (P ⊗[k] B)) ≃ₗ[k] (P ⊗[k] B) :=
    nativeKellerMixedBarExteriorStripNil21 (P ⊗[k] B)
  let tail := TensorProduct.map strip.toLinearMap eR
  let μ := TensorProduct.lift (times F (A:=Sum.inr b₁) (B:=Sum.inl c) (C:=Sum.inl a) h)
  let E := (TensorProduct.assoc k O (P ⊗[k] B) R).symm
  let E' := (TensorProduct.assoc k O P B).symm
  let core := (TensorProduct.map μ eB).comp E'.toLinearMap
  let x₀ := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
  let p₀ := (x₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e
  let y₀ := times F (A:=Sum.inr b₁) (B:=Sum.inl c) (C:=Sum.inl a) h o z
  have hstrip : strip (x₀ ⊗ₜ[k] (z ⊗ₜ[k] y))=z ⊗ₜ[k] y :=
    nativeKellerMixedBarExteriorStripNil_pure21 (z ⊗ₜ[k] y)
  have htail : tail p₀=(z ⊗ₜ[k] y) ⊗ₜ[k] e :=
    (TensorProduct.map_tmul strip.toLinearMap eR (x₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) e).trans
      (congrArg (fun t => t ⊗ₜ[k] e) hstrip)
  have hcore : core (o ⊗ₜ[k] (z ⊗ₜ[k] y))=y₀ ⊗ₜ[k] y := by
    calc
      _ = (TensorProduct.map μ eB) ((o ⊗ₜ[k] z) ⊗ₜ[k] y) :=
        congrArg (TensorProduct.map μ eB) (TensorProduct.assoc_symm_tmul o z y)
      _ = μ (o ⊗ₜ[k] z) ⊗ₜ[k] y := TensorProduct.map_tmul μ eB (o ⊗ₜ[k] z) y
      _ = _ := congrArg (fun t => t ⊗ₜ[k] y)
        (show μ (o ⊗ₜ[k] z)=y₀ by exact TensorProduct.lift.tmul _ _ _)
  change (TensorProduct.map core eR) (E ((TensorProduct.map eO tail) (o ⊗ₜ[k] p₀))) =
    (y₀ ⊗ₜ[k] y) ⊗ₜ[k] e
  calc
    _ = (TensorProduct.map core eR) (E (o ⊗ₜ[k] ((z ⊗ₜ[k] y) ⊗ₜ[k] e))) :=
      congrArg (fun t => (TensorProduct.map core eR) (E t))
        ((TensorProduct.map_tmul eO tail o p₀).trans (congrArg (fun t => o ⊗ₜ[k] t) htail))
    _ = (TensorProduct.map core eR) ((o ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e) :=
      congrArg (TensorProduct.map core eR) (TensorProduct.assoc_symm_tmul o (z ⊗ₜ[k] y) e)
    _ = (core (o ⊗ₜ[k] (z ⊗ₜ[k] y))) ⊗ₜ[k] e :=
      TensorProduct.map_tmul core eR (o ⊗ₜ[k] (z ⊗ₜ[k] y)) e
    _ = _ := congrArg (fun t => t ⊗ₜ[k] e) hcore

def nativeKellerMixedBarExteriorLeftNilSection21 {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (n r : ℤ) :
    NativeKellerMixedBarExteriorLeftReduced21 F a b vB n r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b
        (⟨a,b₁,.nil a,n,vB⟩ : NativeGraphKellerIndex21 b₀ a) 0 r :=
  let O := (L.hom a a).X 0
  let A := nativeHochTensor31 L (.nil a)
  let Q := (M.hom b₁ (F.obj a)).X n ⊗[k] nativeHochTensor31 M vB
  let R := (M.hom b b₀).X r
  let ins := TensorProduct.mk k A Q (nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit)
  (TensorProduct.mk k O ((A ⊗[k] Q) ⊗[k] R) (L.id a)).comp
    (TensorProduct.map ins (LinearMap.id : R →ₗ[k] R))

theorem nativeKellerMixedBarExteriorLeftNilSection_pure21 {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (n r : ℤ)
    (z : (M.hom b₁ (F.obj a)).X n) (y : nativeHochTensor31 M vB) (e : (M.hom b b₀).X r) :
    nativeKellerMixedBarExteriorLeftNilSection21 F a b vB n r ((z ⊗ₜ[k] y) ⊗ₜ[k] e) =
      L.id a ⊗ₜ[k] ((nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e) := by
  let A := nativeHochTensor31 L (.nil a)
  let Q := (M.hom b₁ (F.obj a)).X n ⊗[k] nativeHochTensor31 M vB
  let R := (M.hom b b₀).X r
  let ins := TensorProduct.mk k A Q (nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit)
  let eR : R →ₗ[k] R := LinearMap.id
  change (L.id a) ⊗ₜ[k] ((TensorProduct.map ins eR) ((z ⊗ₜ[k] y) ⊗ₜ[k] e)) = _
  exact congrArg (fun t => (L.id a) ⊗ₜ[k] t) (TensorProduct.map_tmul ins eR (z ⊗ₜ[k] y) e)

theorem nativeKellerMixedBarExteriorLeftNil_degree21 {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) {j m n : ℤ} (r : ℤ) (h : j+m=n) :
    nativeKellerMixedBarExteriorDegree21 (⟨a,b₁,.nil a,n,vB⟩ : NativeGraphKellerIndex21 b₀ a) 0 r =
      nativeKellerMixedBarExteriorDegree21 (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r := by
  change 0+(((0+(n+nativeHochDeg31 vB))+0)+r)=j+(((0+(m+nativeHochDeg31 vB))+0)+r)
  omega

#print axioms nativeKellerMixedBarExteriorLeftNilAug21
#print axioms nativeKellerMixedBarExteriorLeftNilAug_pure21
#print axioms nativeKellerMixedBarExteriorLeftNilSection21
#print axioms nativeKellerMixedBarExteriorLeftNilSection_pure21
#print axioms nativeKellerMixedBarExteriorLeftNil_degree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
