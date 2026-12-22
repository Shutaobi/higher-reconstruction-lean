import HigherReconstruction.PDPure
import HigherReconstruction.PDKunneth

/-!
# Completed maps and differential are the canonical continuous extensions

Both are uniquely determined by their action on the algebraic tensors.
No assumption that arbitrary weak-dual tensors are finite sums.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {X : Type u} [AddCommGroup X] [Module k X] {D : Discrete k X}
variable {F : Arrow A B} {G : Arrow B A} {J : Arrow C D} {K : Arrow D C}

theorem continuous_ext
    (p q : Dual k (V ⊗[k] W) →ₗ[k] Dual k Z)
    (hp : @Continuous _ _ (weak k (V ⊗[k] W)) (weak k Z) p)
    (hq : @Continuous _ _ (weak k (V ⊗[k] W)) (weak k Z) q)
    (he : ∀ l m, p (pairing l m) = q (pairing l m)) : p = q := by
  have he' (x : Dual k V ⊗[k] Dual k W) : p (inclusion x) = q (inclusion x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul l m => exact he l m
  ext l z
  letI := weak k (V ⊗[k] W)
  letI := weak k Z
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  have hp' : IsOpen {f : Dual k (V ⊗[k] W) | p f z = p l z} :=
    (isOpen_discrete ({p l z} : Set k)).preimage ((eval_continuous z).comp hp)
  have hq' : IsOpen {f : Dual k (V ⊗[k] W) | q f z = q l z} :=
    (isOpen_discrete ({q l z} : Set k)).preimage ((eval_continuous z).comp hq)
  obtain ⟨x,hx,hx'⟩ := Rect.dense _ (hp'.inter hq') l ⟨rfl,rfl⟩
  exact Eq.trans (Eq.symm hx) ((LinearMap.congr_fun (he' x) z).trans hx')

theorem completed_apply (F : Arrow A B) (J : Arrow C D) (l : Dual k W) (m : Dual k X) :
    (F.tensor J).pc.f (pairing l m) = pairing (F.pc.f l) (J.pc.f m) := by
  apply TensorProduct.ext';intro x y
  rw [Arrow.pc_apply,Arrow.tensor_apply,pairing_apply,pairing_apply,Arrow.pc_apply,Arrow.pc_apply]

theorem completed_unique (F : Arrow A B) (J : Arrow C D)
    (p : Dual k (W ⊗[k] X) →ₗ[k] Dual k (V ⊗[k] Z))
    (hp : @Continuous _ _ (weak k (W ⊗[k] X)) (weak k (V ⊗[k] Z)) p)
    (he : ∀ l m, p (pairing l m) = pairing (F.pc.f l) (J.pc.f m)) :
    p = (F.tensor J).pc.f :=
  continuous_ext _ _ hp (F.tensor J).pc_continuous
    (fun l m => (he l m).trans (completed_apply F J l m).symm)

theorem completed_d_apply (A : Discrete k V) (B : Discrete k W)
    (l : Dual k V) (m : Dual k W) :
    (A.tensor B).pc.d (pairing l m) =
      pairing (A.pc.d l) m + pairing (transpose A.sign l) (B.pc.d m) := by
  apply TensorProduct.ext';intro x y
  change pairing l m ((A.tensor B).d (x⊗ₜ[k]y)) = _
  rw [Discrete.tensor_d,map_add,LinearMap.add_apply,pairing_apply,pairing_apply,
    pairing_apply,pairing_apply]; rfl

theorem completed_d_unique (A : Discrete k V) (B : Discrete k W)
    (p : Module.End k (Dual k (V ⊗[k] W)))
    (hp : @Continuous _ _ (weak k (V ⊗[k] W)) (weak k (V ⊗[k] W)) p)
    (he : ∀ l m, p (pairing l m) =
       pairing (A.pc.d l) m + pairing (transpose A.sign l) (B.pc.d m)) :
    p = (A.tensor B).pc.d :=
  continuous_ext _ _ hp (transpose_continuous _)
    (fun l m => (he l m).trans (completed_d_apply A B l m).symm)

theorem pc_sign {n : ℤ} {l : Dual k V} (hl : l ∈ A.pc.C n) :
    transpose A.sign l = Discrete.parity k n • l := by
  ext x
  change l (A.sign x) = Discrete.parity k n • l x
  refine A.generate (fun y => l (A.sign y) = Discrete.parity k n • l y) (by simp)
    (fun _ _ p q => by simp only [map_add,p,q,smul_add]) ?_ x
  intro j y hy
  rw [A.sign_on hy,map_smul]
  by_cases h : j=n
  · rw [h]
  · rw [hl _ h _ hy,smul_zero,smul_zero]

theorem completed_kunneth (F : Arrow A B) (J : Arrow C D)
    (hq : QuasiIso F.pc) (hr : QuasiIso J.pc) : QuasiIso (F.tensor J).pc :=
  Arrow.Good.tensor hq hr

#print axioms completed_unique
#print axioms completed_d_unique
#print axioms completed_kunneth
end HigherReconstruction.PCDual

