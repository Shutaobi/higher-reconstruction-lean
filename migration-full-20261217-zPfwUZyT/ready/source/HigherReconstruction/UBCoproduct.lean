import HigherReconstruction.UBTau

/-!
# Descending the coproduct of tests to good truncation

The completed multiplication is dual to a graded differential
coproduct. Its projection kills positive tests, and therefore their
boundaries as well. No topology on an infinite sum of degrees is
silently used in place of degreewise completed multiplication.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Unbounded

variable {A : Space k V} {B : Space k W}
namespace Space
variable (A)

def qq : V ⊗[k] V →ₗ[k] A.quotient ⊗[k] A.quotient := TensorProduct.map A.q A.q

theorem qq_grade {n : ℤ} {t : V⊗[k]V} (h : t∈A.tensorC A n) :
    A.qq t ∈ (A.tau.tensor A.tau).C n := by
  let S := (A.tau.tensor A.tau).C n
  refine A.tensor_induction A n (fun x _ => A.qq x ∈ S)
    ?_ (by dsimp only;rw [map_zero];exact S.zero_mem)
    (fun _ _ _ _ h g => by dsimp only at *;rw [map_add];exact S.add_mem h g)
    (fun _ _ _ h => by dsimp only at *;rw [map_smul];exact S.smul_mem _ h) t h
  intro i j x y he hx hy _
  dsimp only
  subst n
  rw [qq,TensorProduct.map_tmul]
  exact A.tau.tensor_mem A.tau (A.q_grade hx) (A.q_grade hy)

theorem qq_d (t : V⊗[k]V) :
    A.qq (A.tensorD A t) = (A.tau.tensor A.tau).d (A.qq t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t s ht hs => rw [map_add,map_add,ht,hs,map_add,map_add]
  | tmul x y =>
    rw [A.tensorD_pure,qq,map_add,TensorProduct.map_tmul,TensorProduct.map_tmul,
      TensorProduct.map_tmul,Discrete.tensor_d,A.q_sign]
    rfl

end Space

structure Coproduct (A : Space k V) where
  p : V →ₗ[k] V⊗[k]V
  graded : ∀ {n x}, x∈A.C n → p x ∈ A.tensorC A n
  comm : ∀ x, p (A.d x) = A.tensorD A (p x)

namespace Coproduct
variable (m : Coproduct A)

def mul (x y : Dual k V) : Dual k V := transpose m.p (pairing x y)

theorem killed : A.drop ≤ LinearMap.ker (A.qq.comp m.p) := by
  have hp (n : ℤ) (hn : 0 < n) (x : V) (hx : x∈A.C n) : A.qq (m.p x) = 0 :=
    (A.tau.tensor A.tau).nonpos hn (A.qq_grade (m.graded hx))
  apply A.killed
  · exact hp
  · intro x hx
    rw [LinearMap.comp_apply,m.comm,A.qq_d,hp 1 (by decide) x hx,map_zero]

def tau : Arrow A.tau (A.tau.tensor A.tau) where
  f := A.drop.liftQ _ m.killed
  graded := by rintro _ _ ⟨x,hx,rfl⟩;exact A.qq_grade (m.graded hx)
  comm := by
    intro t
    obtain ⟨x,rfl⟩ := A.onto t
    change A.qq (m.p (A.d x)) = (A.tau.tensor A.tau).d (A.qq (m.p x))
    rw [m.comm,A.qq_d]

theorem tau_formula (x y : Dual k A.quotient) :
    transpose A.q (m.tau.mulTest x y) = m.mul (transpose A.q x) (transpose A.q y) := by
  apply LinearMap.ext;intro v
  exact pair_map A.q A.q (m.p v) x y

#print axioms tau_formula
#print axioms tau
end Coproduct
end Unbounded
end HigherReconstruction.PCDual
