import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotal21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroAug21

/-! The original augmentation on the actual exterior total. On a nil/nil
cell, forget only the two native lifted scalar factors by their tensor
unitors, and use the checked original arity-zero augmentation. Every
positive-arity cell has zero augmentation. No chain law is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private def nativeKellerMixedBarExteriorTotalLeftNilScalar21 (P : Type*) [AddCommGroup P] [Module k P] :
    (ULift.{v} k ⊗[k] P) ≃ₗ[k] P :=
  (TensorProduct.congr (show ULift.{v} k ≃ₗ[k] k from ULift.moduleEquiv)
    (LinearEquiv.refl k P)).trans (TensorProduct.lid k P)

private theorem nativeKellerMixedBarExteriorTotalLeftNilScalar_pure21 {P : Type*}
    [AddCommGroup P] [Module k P] (x : P) :
    nativeKellerMixedBarExteriorTotalLeftNilScalar21 P (ULift.up.{v} (1 : k) ⊗ₜ[k] x)=x := by
  change (TensorProduct.lid k P)
    (TensorProduct.congr (show ULift.{v} k ≃ₗ[k] k from ULift.moduleEquiv)
      (LinearEquiv.refl k P) (ULift.up.{v} (1 : k) ⊗ₜ[k] x))=x
  rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,TensorProduct.lid_tmul]
  exact one_smul k x

def nativeKellerMixedBarExteriorTotalZeroIndex21 (c : S) (d : T) {n : ℤ}
    (j m r : ℤ) (e : j+(m+r)=n) : NativeKellerMixedBarZeroIndex21 S T n :=
  ⟨c,d,j,m,r,m+r,rfl,e⟩

def nativeKellerMixedBarExteriorTotalNilToZeroCell21 {n : ℤ}
    (c : S) (d : T) (j m r : ℤ) (e : j+(m+r)=n) :
    NativeKellerMixedBarExteriorCell21 F a b (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c) j r →ₗ[k]
      NativeKellerMixedBarZeroCell21 F a b n (nativeKellerMixedBarExteriorTotalZeroIndex21 c d j m r e) :=
  let O := (L.hom c a).X j
  let P := (M.hom d (F.obj c)).X m
  let R := (M.hom b d).X r
  let stripR := nativeHochSingletonTensorEquiv21 M d (F.obj c) m
  let stripL := nativeKellerMixedBarExteriorTotalLeftNilScalar21 P
  let strip := stripL.toLinearMap.comp (TensorProduct.map (LinearMap.id : ULift.{v} k →ₗ[k] ULift.{v} k) stripR.toLinearMap)
  TensorProduct.map (LinearMap.id : O →ₗ[k] O) (TensorProduct.map strip (LinearMap.id : R →ₗ[k] R))

theorem nativeKellerMixedBarExteriorTotalNilToZeroCell_pure21 {n : ℤ}
    (c : S) (d : T) (j m r : ℤ) (e : j+(m+r)=n)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    nativeKellerMixedBarExteriorTotalNilToZeroCell21 F a b c d j m r e
      (o ⊗ₜ[k] (((nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit) ⊗ₜ[k]
        (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit)) ⊗ₜ[k] y)) =
      o ⊗ₜ[k] (x ⊗ₜ[k] y) := by
  let O := (L.hom c a).X j
  let P := (M.hom d (F.obj c)).X m
  let R := (M.hom b d).X r
  let α := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
  let β := nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit
  let stripR := nativeHochSingletonTensorEquiv21 M d (F.obj c) m
  let stripL : (ULift.{v} k ⊗[k] P) ≃ₗ[k] P :=
    nativeKellerMixedBarExteriorTotalLeftNilScalar21 (k:=k) P
  let idS : ULift.{v} k →ₗ[k] ULift.{v} k := LinearMap.id
  let idO : O →ₗ[k] O := LinearMap.id
  let idR : R →ₗ[k] R := LinearMap.id
  let f := TensorProduct.map idS stripR.toLinearMap
  let strip := stripL.toLinearMap.comp f
  have hr : f (α ⊗ₜ[k] (x ⊗ₜ[k] β))=α ⊗ₜ[k] x :=
    (TensorProduct.map_tmul idS stripR.toLinearMap α (x ⊗ₜ[k] β)).trans
      (congrArg (fun z => α ⊗ₜ[k] z) (nativeHochSingletonTensorEquiv_pure21 M x))
  have hl : strip (α ⊗ₜ[k] (x ⊗ₜ[k] β))=x :=
    (congrArg stripL hr).trans (nativeKellerMixedBarExteriorTotalLeftNilScalar_pure21 x)
  let carry := TensorProduct.map strip idR
  have hc : carry ((α ⊗ₜ[k] (x ⊗ₜ[k] β)) ⊗ₜ[k] y)=x ⊗ₜ[k] y :=
    (TensorProduct.map_tmul strip idR _ y).trans (congrArg (fun z => z ⊗ₜ[k] y) hl)
  exact (TensorProduct.map_tmul idO carry o ((α ⊗ₜ[k] (x ⊗ₜ[k] β)) ⊗ₜ[k] y)).trans
    (congrArg (fun z => o ⊗ₜ[k] z) hc)

def nativeKellerMixedBarExteriorTotalZeroProjectCell21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarZero21 F a b n := by
  rcases i with ⟨d₀,c₁,⟨c,d,vA,m,vB⟩,j,r,e⟩
  cases vA with
  | nil =>
    cases vB with
    | nil =>
      have h : j+(m+r)=n := by
        change j+((0+(m+0))+0+r)=n at e
        omega
      exact (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T n)
        (NativeKellerMixedBarZeroCell21 F a b n) (nativeKellerMixedBarExteriorTotalZeroIndex21 _ _ j m r h)).comp
        (nativeKellerMixedBarExteriorTotalNilToZeroCell21 F a b _ _ j m r h)
    | cons _ _ => exact 0
  | cons _ _ => exact 0

def nativeKellerMixedBarExteriorTotalZeroProject21 (n : ℤ) :
    NativeKellerMixedBarExteriorTotal21 F a b n →ₗ[k] NativeKellerMixedBarZero21 F a b n :=
  DirectSum.toModule k (NativeKellerMixedBarExteriorIndex21 S T n) (NativeKellerMixedBarZero21 F a b n)
    (nativeKellerMixedBarExteriorTotalZeroProjectCell21 F a b n)

theorem nativeKellerMixedBarExteriorTotalZeroProject_put21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalZeroProject21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x) =
      nativeKellerMixedBarExteriorTotalZeroProjectCell21 F a b n i x := by
  simp only [nativeKellerMixedBarExteriorTotalZeroProject21,nativeKellerMixedBarExteriorTotalPut21,DirectSum.toModule_lof]

theorem nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 {n : ℤ}
    (c : S) (d : T) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c) j r=n)
    (e' : j+(m+r)=n) (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨d,c,⟨c,d,.nil c,m,.nil d⟩,j,r,e⟩
    nativeKellerMixedBarExteriorTotalZeroProject21 F a b n
      (nativeKellerMixedBarExteriorTotalPut21 F a b n i
        (o ⊗ₜ[k] (((nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit) ⊗ₜ[k]
          (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit)) ⊗ₜ[k] y))) =
      nativeKellerMixedBarZeroPure21 F a b n (nativeKellerMixedBarExteriorTotalZeroIndex21 c d j m r e') o x y := by
  intro i
  let i₀ := nativeKellerMixedBarExteriorTotalZeroIndex21 c d j m r e'
  let t := o ⊗ₜ[k] (((nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit) ⊗ₜ[k]
    (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit)) ⊗ₜ[k] y)
  exact (nativeKellerMixedBarExteriorTotalZeroProject_put21 F a b n i t).trans
    (congrArg (DirectSum.lof k (NativeKellerMixedBarZeroIndex21 S T n) (NativeKellerMixedBarZeroCell21 F a b n) i₀)
      (nativeKellerMixedBarExteriorTotalNilToZeroCell_pure21 F a b c d j m r e' o x y))

def nativeKellerMixedBarExteriorTotalAugment21 (n : ℤ) :
    NativeKellerMixedBarExteriorTotal21 F a b n →ₗ[k] (M.hom b (F.obj a)).X n :=
  (nativeKellerMixedBarZeroAug21 F a b n).comp (nativeKellerMixedBarExteriorTotalZeroProject21 F a b n)

#print axioms nativeKellerMixedBarExteriorTotalNilToZeroCell_pure21
#print axioms nativeKellerMixedBarExteriorTotalZeroProject21
#print axioms nativeKellerMixedBarExteriorTotalZeroProject_put21
#print axioms nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21
#print axioms nativeKellerMixedBarExteriorTotalAugment21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
