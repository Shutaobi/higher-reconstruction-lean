import HigherReconstruction.HHSharpFree

/-!
# §4: the literal two-level semifree right module

The cell indexed by i has degree |aᵢ|−1 and boundary e₀ · aᵢ.
No exactness is built into the definition, and no hypothesis says
that the resulting Hom groups have the desired rank.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}


structure Cells (P : DGSide M Q) (I : Type u) where
  zero : P.dQ = 0
  residue : R →ₐ[k] k
  deg : I → ℤ
  a : I → Q
  hom : ∀ i, a i ∈ P.weight (deg i)
  aug : ∀ i, residue (P.π (a i)) = 0

namespace Cells
variable (C : Cells P I)

def w : Option I → ℤ
  | none => 0
  | some i => C.deg i - 1

def b : Option I → Q
  | none => 0
  | some i => C.a i

theorem b_grade (j : Option I) : C.b j ∈ P.weight (C.w j + 1) := by
  cases j with
  | none => exact Submodule.zero_mem _
  | some i => simpa only [w,b,sub_add_cancel] using C.hom i

def attach : (Option I →₀ Q) →ₗ[k] Q :=
  Finsupp.lsum k (fun i => LinearMap.mul k Q (C.b i))

theorem attach_single (j : Option I) (x : Q) :
    C.attach (Finsupp.single j x) = C.b j * x := by
  rw [attach,Finsupp.lsum_single]
  rfl

theorem attach_none (x : Q) : C.attach (Finsupp.single none x) = 0 := by
  rw [attach_single,b,zero_mul]

theorem attach_grade {j : ℤ} {x : Option I →₀ Q}
    (hx : x ∈ Free.weight P C.w j) : C.attach x ∈ P.weight (j+1) := by
  rw [attach,Finsupp.lsum_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  rw [show j+1 = C.w i+1+(j-C.w i) by omega]
  exact P.mul_grade (C.b_grade i) (hx i)

def δ : (Option I →₀ Q) →ₗ[k] (Option I →₀ Q) :=
  (Finsupp.lsingle none).comp C.attach

theorem δ_apply (x : Option I →₀ Q) : C.δ x = Finsupp.single none (C.attach x) := rfl

theorem δ_single (i : Option I) (x : Q) :
    C.δ (Finsupp.single i x) = Finsupp.single none (C.b i * x) := by
  rw [δ_apply,attach_single]

theorem δ_gen (i : Option I) :
    C.δ (Finsupp.single i 1) = Finsupp.single none (C.b i) := by
  rw [δ_single,mul_one]

theorem δ_right (x : Option I →₀ Q) (q : Q) :
    C.δ ((Free.right k Q _).act q x) = (Free.right k Q _).act q (C.δ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ r s => simp only [map_add,r,s]
  | single i a => rw [Free.right_single,δ_single,δ_single,Free.right_single,mul_assoc]

def dg : Target P (Option I →₀ Q) where
  action := Free.right k Q _
  δ := C.δ
  weight := Free.weight P C.w
  square x := by rw [δ_apply,δ_apply,attach_none,Finsupp.single_zero]
  δ_grade j _ hx := by
    rw [δ_apply]
    simpa only [w,zero_add] using Free.single_mem P C.w none (C.attach_grade hx)
  act_grade _ _ hx a := Free.act_mem P C.w hx (P.atom_weight a)
  leibniz _ x _ q := by rw [C.zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,
    smul_zero,add_zero,δ_right]

end Cells

end HigherReconstruction.HHSharp
