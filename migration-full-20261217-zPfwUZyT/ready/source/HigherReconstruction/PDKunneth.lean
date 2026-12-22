import HigherReconstruction.PDTensor

/-!
# Completed Künneth comparison over an arbitrary discrete field

The duality model of completed tensor is (V ⊗ W)*, weak dual of
the tensor of test vectors. The homotopy downstairs is the *graded*
sum H ⊗ id + (g f) ⊗ H', with its Koszul sign.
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

namespace Arrow
namespace Retract

variable (h : Retract F G) (t : Retract J K)

theorem sign_h (x : V) : A.sign (h.H x) = -h.H (A.sign x) := by
  refine A.generate (fun v => A.sign (h.H v) = -h.H (A.sign v))
    (by simp) (fun _ _ p q => by simp only [map_add,p,q,neg_add]) ?_ x
  intro n v hv
  rcases le_or_gt (n+1) 0 with hn|hn
  · have hs := Discrete.parity_pred k hn
    rw [add_sub_cancel_right] at hs
    rw [A.sign_on (h.graded hv),A.sign_on hv,map_smul,hs,neg_smul,neg_neg]
  · rw [A.sign_on hv,map_smul,A.nonpos hn (h.graded hv)]
    simp

def tensorH : Module.End k (V ⊗[k] Z) :=
  TensorProduct.map h.H LinearMap.id +
    TensorProduct.map (A.sign.comp (G.f.comp F.f)) t.H

theorem tensorH_apply (x : V) (y : Z) :
    h.tensorH t (x⊗ₜ[k]y) = h.H x⊗ₜ[k]y + A.sign (G.f (F.f x))⊗ₜ[k]t.H y := by
  simp only [tensorH,LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearMap.comp_apply]

theorem tensorH_graded {n : ℤ} {z : V ⊗[k] Z} (hz : z ∈ (A.tensor C).C n) :
    h.tensorH t z ∈ (A.tensor C).C (n+1) := by
  let U := (A.tensor C).C (n+1)
  refine A.tensor_induction C n (fun u _ => h.tensorH t u ∈ U)
    ?_ (by dsimp only;rw [map_zero]; exact U.zero_mem)
    (fun _ _ _ _ p q => by dsimp only;rw [map_add];exact U.add_mem p q)
    (fun _ _ _ p => by dsimp only;rw [map_smul];exact U.smul_mem _ p) z hz
  intro i j x y hij hx hy _
  dsimp only
  rw [tensorH_apply]
  apply U.add_mem
  · have a := A.tensor_mem C (h.graded hx) hy
    rw [show i+1+j=n+1 by omega] at a
    exact a
  · have p := G.graded (F.graded hx)
    have q : A.sign (G.f (F.f x)) ∈ A.C i := by
      rw [A.sign_on p]; exact (A.C i).smul_mem _ p
    have a := A.tensor_mem C q (t.graded hy)
    rw [show i+(j+1)=n+1 by omega] at a
    exact a

theorem tensorH_hom (z : V ⊗[k] Z) :
    (A.tensor C).d (h.tensorH t z) + h.tensorH t ((A.tensor C).d z) +
      (G.tensor K).f ((F.tensor J).f z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    exact Eq.trans (by abel) (congrArg₂ (·+·) hx hy)
  | tmul x y =>
    have rhs : (A.d (h.H x) + h.H (A.d x))⊗ₜ[k]y +
        (G.f (F.f x))⊗ₜ[k](C.d (t.H y) + t.H (C.d y) + K.f (J.f y)) = x⊗ₜ[k]y := by
      rw [t.hom,← TensorProduct.add_tmul,h.hom]
    simp only [TensorProduct.add_tmul,TensorProduct.tmul_add] at rhs
    simp only [tensor_apply,tensorH_apply,Discrete.tensor_d,map_add,F.comm,G.comm,F.sign_comm,
      G.sign_comm,A.sign_sq,A.sign_d,h.sign_h,TensorProduct.neg_tmul]
    exact Eq.trans (by abel) rhs

def tensor : Retract (F.tensor J) (G.tensor K) :=
  ⟨h.tensorH t,h.tensorH_graded t,h.tensorH_hom t⟩

end Retract

def Equiv.tensor (e : Equiv F) (l : Equiv J) : Equiv (F.tensor J) :=
  ⟨e.inv.tensor l.inv,e.left.tensor l.left,e.right.tensor l.right⟩

theorem Good.tensor (h : F.Good) (t : J.Good) : (F.tensor J).Good := by
  obtain ⟨e⟩ := F.equiv_of_good h
  obtain ⟨l⟩ := J.equiv_of_good t
  exact (e.tensor l).good

#print axioms Good.tensor
end Arrow
end HigherReconstruction.PCDual

