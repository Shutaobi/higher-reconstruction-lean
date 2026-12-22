import HigherReconstruction.HHBarEvaluation
import HigherReconstruction.HHBarDescent

/-!
# §4 (4.2): from S⊗B → T to the free right-Q terms

S,T are right R-modules, restricted along the strict quotient Q → R.
This file derives the identification with right-Q-equivariant cochains
on (S ⊗ B) ⊗ Q by evaluation at 1. Equivariance is imposed on all q,r in Q.
No freeness or dimension hypothesis is imposed on S or T themselves.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

/-- Coordinates of the dg side. We use b₁(sx) = -s(dx),
b₂(sx,sy) = (-1)^|sx| s(xy). The only additional operations here
are the ordinary algebra Q, its k-basis identification and its strict
degree-zero quotient. The differential is reconstructed from b₁. -/
structure DGSide (M : Model k A R) (Q : Type*) [Ring Q] [Algebra k Q] where
  unsuspend : Letters k A ≃ₗ[k] Q
  π : Q →ₐ[k] R
  proj : ∀ x, π (unsuspend x) = M.proj x
  one : unsuspend (Finsupp.single M.u 1) = 1
  binary : ∀ a b, unsuspend (M.m [a,b]) =
    koszulSign k (M.g a) • (unsuspend (Finsupp.single a 1) * unsuspend (Finsupp.single b 1))
  higher : ∀ w, 3 ≤ w.length → M.m w = 0

variable {M : Model k A R} (P : DGSide M Q)

noncomputable def DGSide.dQ : Q →ₗ[k] Q :=
  -P.unsuspend.toLinearMap.comp (M.d₁.comp P.unsuspend.symm.toLinearMap)

@[simp] theorem DGSide.dQ_apply (x : Letters k A) :
    P.dQ (P.unsuspend x) = -P.unsuspend (M.d₁ x) := by simp [dQ]

theorem DGSide.dQ_sq (q : Q) : P.dQ (P.dQ q) = 0 := by
  obtain ⟨x,rfl⟩ := P.unsuspend.surjective q
  rw [P.dQ_apply,map_neg,P.dQ_apply,← LinearMap.comp_apply,M.d₁_sq]
  simp

theorem DGSide.dQ_one : P.dQ 1 = 0 := by
  rw [← P.one,P.dQ_apply,M.d₁_unit,map_zero,neg_zero]

theorem DGSide.π_dQ (q : Q) : P.π (P.dQ q) = 0 := by
  obtain ⟨x,rfl⟩ := P.unsuspend.surjective q
  have kill : M.proj.comp M.d₁ = 0 := by
    apply ext_letter
    intro a
    rw [LinearMap.comp_apply, Model.d₁, unary_single, M.projUnary,LinearMap.zero_apply]
  rw [P.dQ_apply,map_neg,P.proj,← LinearMap.comp_apply, kill,LinearMap.zero_apply,neg_zero]

abbrev FreeTerm (k A S Q : Type*) [Field k] [AddCommGroup S] [Module k S]
    [Ring Q] [Algebra k Q] := (S ⊗[k] Words k A) ⊗[k] Q

abbrev OnFree (k A S T Q : Type*) [Field k] [AddCommGroup S] [Module k S]
    [AddCommGroup T] [Module k T] [Ring Q] [Algebra k Q] := FreeTerm k A S Q →ₗ[k] T

variable (W : RightAct k R T)

def rightLinear (F : OnFree k A S T Q) : Prop :=
  ∀ (x : S ⊗[k] Words k A) (q r : Q), F (x ⊗ₜ[k] (q*r)) = W.act (P.π r) (F (x ⊗ₜ[k] q))

def normalizedFree (p : ℤ) (F : OnFree k A S T Q) : Prop :=
  ∀ s w q, (M.u ∈ w ∨ degree M.g w ≠ -p) → F ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = 0

def freeCochains (S : Type*) [AddCommGroup S] [Module k S] (p : ℤ) :
    Submodule k (OnFree k A S T Q) where
  carrier := {F | rightLinear P W F ∧ normalizedFree (M:=M) p F}
  zero_mem' := by
    constructor
    · intro x q r; simp
    · intro _ _ _ _; rfl
  add_mem' := by
    intro F G hf hg
    constructor
    · intro x q r
      simp only [LinearMap.add_apply,hf.1 x q r,hg.1 x q r,map_add]
    · intro s w q hw
      simp only [LinearMap.add_apply,hf.2 s w q hw,hg.2 s w q hw,add_zero]
  smul_mem' := by
    intro a F hf
    constructor
    · intro x q r
      simp only [LinearMap.smul_apply,hf.1 x q r,map_smul]
    · intro s w q hw
      simp only [LinearMap.smul_apply,hf.2 s w q hw,smul_zero]

theorem mem_free {p : ℤ} {F : OnFree k A S T Q} :
    F ∈ freeCochains P W S p ↔ rightLinear P W F ∧ normalizedFree (M:=M) p F := Iff.rfl

/-- Extension of ψ to the freely generated right Q-module. -/
noncomputable def extendQ (ψ : Evaluated k A S T) : OnFree k A S T Q :=
  TensorProduct.lift (((W.act.comp P.π.toLinearMap).flip).comp ψ)

@[simp] theorem extendQ_apply (ψ : Evaluated k A S T) (x : S ⊗[k] Words k A) (q : Q) :
    extendQ P W ψ (x ⊗ₜ[k] q) = W.act (P.π q) (ψ x) := rfl

theorem extendQ_mem {p : ℤ} {ψ : Evaluated k A S T}
    (hψ : ψ ∈ barCochains k S T M.g M.u p) : extendQ P W ψ ∈ freeCochains P W S p := by
  apply (mem_free P W).mpr
  constructor
  · intro x q r
    rw [extendQ_apply,extendQ_apply,map_mul,W.mul]
  · intro s w q hw
    rw [extendQ_apply,mem_bar.mp hψ s w hw,map_zero]

noncomputable def atOne (F : OnFree k A S T Q) : Evaluated k A S T :=
  F.comp ((TensorProduct.mk k (S ⊗[k] Words k A) Q).flip 1)

@[simp] theorem atOne_apply (F : OnFree k A S T Q) (x : S ⊗[k] Words k A) :
    atOne F x = F (x ⊗ₜ[k] 1) := rfl

theorem atOne_mem {p : ℤ} {F : OnFree k A S T Q} (hf : F ∈ freeCochains P W S p) :
    atOne F ∈ barCochains k S T M.g M.u p :=
  mem_bar.mpr fun s w hw => ((mem_free P W).mp hf).2 s w 1 hw

theorem extendQ_atOne {F : OnFree k A S T Q} (hF : rightLinear P W F) :
    extendQ P W (atOne F) = F := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro q
  change W.act (P.π q) (F (x ⊗ₜ[k] 1)) = F (x ⊗ₜ[k] q)
  rw [← hF,one_mul]

theorem atOne_extendQ (ψ : Evaluated k A S T) : atOne (extendQ P W ψ) = ψ := by
  apply LinearMap.ext
  intro x
  rw [atOne_apply,extendQ_apply,map_one,W.one]

noncomputable def freeIso (S : Type*) [AddCommGroup S] [Module k S] (p : ℤ) :
    barCochains k S T M.g M.u p ≃ₗ[k] freeCochains P W S p where
  toFun ψ := ⟨extendQ P W ψ.val, extendQ_mem P W ψ.property⟩
  invFun F := ⟨atOne F.val, atOne_mem P W F.property⟩
  left_inv ψ := Subtype.ext (atOne_extendQ P W ψ.val)
  right_inv F := Subtype.ext (extendQ_atOne P W ((mem_free P W).mp F.property).1)
  map_add' ψ χ := by
    apply Subtype.ext
    change extendQ P W (ψ.val + χ.val) = extendQ P W ψ.val + extendQ P W χ.val
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro q
    change W.act (P.π q) (ψ.val x + χ.val x) = W.act (P.π q) (ψ.val x) + W.act (P.π q) (χ.val x)
    rw [map_add]
  map_smul' a ψ := by
    apply Subtype.ext
    change extendQ P W (a • ψ.val) = a • extendQ P W ψ.val
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro q
    change W.act (P.π q) (a • ψ.val x) = a • W.act (P.π q) (ψ.val x)
    rw [map_smul]

end HigherReconstruction.HHBarMap

