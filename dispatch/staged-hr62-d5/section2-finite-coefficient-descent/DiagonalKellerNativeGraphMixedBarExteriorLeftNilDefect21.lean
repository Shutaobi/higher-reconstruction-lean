import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftNilAug21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftASector21

/-! In the old empty A case there is no inherited A/P_F seam.
After inserting the old exterior arrow the new singleton's seam
is exactly minus the original left augmentation followed by the
unit section. Together with the first outward face this gives
the two different original summands of id - section * augmentation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorLeftNilSeam_roster21 {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (j m : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ c := ⟨c,b₁,.nil c,m,vB⟩
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let face : NativeKellerMixedInternalFace21 F I' :=
      nativeKellerMixedLeftSeamFace21 F (a₀:=c) (.nil a) vB j m
    nativeKellerMixedLeftSeamFaces21 F I = [] ∧ nativeKellerMixedLeftSeamFaces21 F I' = [face] :=
  ⟨rfl,nativeKellerMixedLeftSeamFaces_append21 F (a₀:=c) (.nil a) vB j m⟩

private theorem nativeKellerMixedBarExteriorNil_tmulExt21 {O A P B R V : Type*}
    [AddCommGroup O] [Module k O] [AddCommGroup A] [Module k A] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R] [AddCommGroup V] [Module k V]
    (f g : (O ⊗[k] ((A ⊗[k] (P ⊗[k] B)) ⊗[k] R)) →ₗ[k] V)
    (h : ∀ o x z y e, f (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e)) =
      g (o ⊗ₜ[k] ((x ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e))) : f=g := by
  apply TensorProduct.ext'
  intro o q
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul w e =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x yz =>
      induction yz using TensorProduct.induction_on with
      | zero => simp
      | tmul z y => exact h o x z y e
      | add h₀ h₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,TensorProduct.add_tmul,ih₀,ih₁]
    | add w₀ w₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,TensorProduct.add_tmul,ih₀,ih₁]
  | add q₀ q₁ ih₀ ih₁ => simp [TensorProduct.tmul_add,ih₀,ih₁]

theorem nativeKellerMixedBarExteriorLeftNilSeam_extra21 {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (j m r : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ c := ⟨c,b₁,.nil c,m,vB⟩
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let J : NativeGraphKellerIndex21 b₀ a := ⟨a,b₁,.nil a,j+m,vB⟩
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let d : NativeKellerMixedBarExteriorCell21 F a b I' 0 r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J 0 r :=
      nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=c) (.nil a) vB 0 j m r
    let aug := nativeKellerMixedBarExteriorLeftNilAug21 F a b (c:=c) vB r (rfl : j+m=j+m)
    let ins := nativeKellerMixedBarExteriorLeftNilSection21 F a b vB (j+m) r
    d.comp s = -(ins.comp aug) := by
  intro I I' J s d aug ins
  let lhs := d.comp s
  let rhs := -(ins.comp aug)
  change lhs=rhs
  apply nativeKellerMixedBarExteriorNil_tmulExt21
  intro o w z y e
  let O := (L.hom c a).X j
  let A := nativeHochTensor31 L (.nil c)
  let P := (M.hom b₁ (F.obj c)).X m
  let B := nativeHochTensor31 M vB
  let R := (M.hom b b₀).X r
  let enter : A →ₗ[k] NativeKellerMixedBarExteriorCell21 F a b I j r :=
    (TensorProduct.mk k O ((A ⊗[k] (P ⊗[k] B)) ⊗[k] R) o).comp
      (((TensorProduct.mk k (A ⊗[k] (P ⊗[k] B)) R).flip e).comp
        ((TensorProduct.mk k A (P ⊗[k] B)).flip (z ⊗ₜ[k] y)))
  have he : lhs.comp enter=rhs.comp enter := by
    apply nativeHochTensor_ext31 (L:=L) (.nil c)
    intro pt
    cases pt
    let X₀ := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
    let X := nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit
    let q := o ⊗ₜ[k] ((X₀ ⊗ₜ[k] (z ⊗ₜ[k] y)) ⊗ₜ[k] e)
    let z' := times F (A:=Sum.inr b₁) (B:=Sum.inl c) (C:=Sum.inl a) (rfl : j+m=j+m) o z
    let pack := nativeKellerMixedBarExteriorMiddleAt21 F a b J 0 r (L.id a) X y e
    have hL : d (s q) = pack (twist (0+nativeHochDeg31 (.nil a)) (-z')) :=
      (congrArg d (nativeKellerMixedBarExteriorLeftExtra_pure21 F a b I j r o X₀ (z ⊗ₜ[k] y) e)).trans
        (nativeKellerMixedBarExteriorLeftSeam_pure21 F a b (.nil a) vB 0 j m r
          (L.id a) PUnit.unit o z y e)
    have hz : twist (0+nativeHochDeg31 (.nil a)) (-z') = -z' := by
      change twist 0 (-z') = -z'
      simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
    have hR : ins (aug q) = pack z' :=
      (congrArg ins
        (nativeKellerMixedBarExteriorLeftNilAug_pure21 F a b vB r (rfl : j+m=j+m) o z y e)).trans
          (nativeKellerMixedBarExteriorLeftNilSection_pure21 F a b vB (j+m) r z' y e)
    change d (s q) = -(ins (aug q))
    exact hL.trans ((congrArg pack hz).trans ((map_neg pack z').trans (congrArg Neg.neg hR.symm)))
  exact LinearMap.congr_fun he w

theorem nativeKellerMixedBarExteriorLeftNilSector_defect21 {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (j m r : ℤ)
    {V : Type h} [AddCommGroup V] [Module k V]
    (keep : NativeKellerMixedBarExteriorCell21 F a b
        (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r →ₗ[k] V)
    (read : NativeKellerMixedBarExteriorCell21 F a b
        (⟨a,b₁,.nil a,j+m,vB⟩ : NativeGraphKellerIndex21 b₀ a) 0 r →ₗ[k] V)
    (x : NativeKellerMixedBarExteriorCell21 F a b
        (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r) :
    let I : NativeGraphKellerIndex21 b₀ c := ⟨c,b₁,.nil c,m,vB⟩
    let I' := nativeGraphKellerIndexPrepend21 a j I
    let J : NativeGraphKellerIndex21 b₀ a := ⟨a,b₁,.nil a,j+m,vB⟩
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I j r
    let out := nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a) I r (zero_add j)
    let d : NativeKellerMixedBarExteriorCell21 F a b I' 0 r →ₗ[k]
        NativeKellerMixedBarExteriorCell21 F a b J 0 r :=
      nativeKellerMixedBarExteriorLeftSeam21 F a b (a₀:=c) (.nil a) vB 0 j m r
    let aug := nativeKellerMixedBarExteriorLeftNilAug21 F a b (c:=c) vB r (rfl : j+m=j+m)
    let ins := nativeKellerMixedBarExteriorLeftNilSection21 F a b vB (j+m) r
    keep (out (s x)) + read (d (s x)) = keep x - read (ins (aug x)) := by
  intro I I' J s out d aug ins
  have hOut : out (s x)=x := by
    change (twist 0 (nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a) I r (zero_add j))) (s x)=x
    simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
    exact LinearMap.congr_fun (nativeKellerMixedBarExteriorLeftOuter_extra21 F a b I j r) x
  have hSeam : d (s x)=-(ins (aug x)) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorLeftNilSeam_extra21 F a b (c:=c) vB j m r) x
  calc
    _ = keep x+read (-(ins (aug x))) := congrArg₂ (· + ·) (congrArg keep hOut) (congrArg read hSeam)
    _ = keep x+ -(read (ins (aug x))) := congrArg (fun t => keep x+t) (map_neg read (ins (aug x)))
    _ = _ := (sub_eq_add_neg _ _).symm

#print axioms nativeKellerMixedBarExteriorLeftNilSeam_roster21
#print axioms nativeKellerMixedBarExteriorLeftNilSeam_extra21
#print axioms nativeKellerMixedBarExteriorLeftNilSector_defect21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
