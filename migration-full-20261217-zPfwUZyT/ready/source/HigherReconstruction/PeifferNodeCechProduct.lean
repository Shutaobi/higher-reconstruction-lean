import HigherReconstruction.PeifferNodeSections
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear

/-! # Ring and module compatibility for the Čech section calculation
The multiplication below is the actual monoid algebra convolution:
the first coordinate is s, the second is u, the third is t or t⁻¹.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]
open Finsupp

def mul {I : Type} [AddCommMonoid I] : (I →₀ k) →ₗ[k] (I →₀ k) →ₗ[k] (I →₀ k) :=
  LinearMap.mul k (AddMonoidAlgebra k I)

theorem mul_single {I : Type} [AddCommMonoid I] (p q : I) (x y : k) :
    mul k (single p x) (single q y) = single (p+q) (x*y) :=
  AddMonoidAlgebra.single_mul_single p q x y

theorem mul_sum {I : Type} [AddCommMonoid I] (x y : I →₀ k) :
    mul k x y = ∑ p ∈ x.support, ∑ q ∈ y.support, single (p+q) (x p*y q) := by
  exact AddMonoidAlgebra.mul_def (R:=k) (M:=I) x y

def forward (j : ℤ) : Overlap k →ₗ[k] (Poly →₀ k) := Finsupp.lmapDomain k k (original j)

theorem forward_single (j : ℤ) (p : Weight) (a : k) :
    forward k j (single p a) = single (original j p) a := Finsupp.mapDomain_single

theorem forward_sum (j : ℤ) (x : Overlap k) :
    forward k j x = ∑ p ∈ x.support, single (original j p) (x p) := by rfl

theorem forward_mul {j : ℤ} {x y : Overlap k}
    (hx : x ∈ Common k 0) (hy : y ∈ Common k j) :
    forward k j (mul k x y) = mul k (forward k 0 x) (forward k j y) := by
  rw [mul_sum,forward_sum k 0,forward_sum k j y]
  simp only [map_sum,forward_single,LinearMap.sum_apply,mul_single]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro p hp
  rw [monomial ((mem_supported k _).mp hx hp) ((mem_supported k _).mp hy hq)]

theorem closed {j : ℤ} {x y : Overlap k}
    (hx : x ∈ Common k 0) (hy : y ∈ Common k j) : mul k x y ∈ Common k j := by
  rw [mul_sum]
  refine Submodule.sum_mem _ (fun p hp => Submodule.sum_mem _ (fun q hq => ?_))
  apply Finsupp.single_mem_supported
  have a : 0 ≤ p.2.2 ∧ p.2.2 ≤ 2*(p.2.1:ℤ)+0 := (mem_supported k _).mp hx hp
  have b : 0 ≤ q.2.2 ∧ q.2.2 ≤ 2*(q.2.1:ℤ)+j := (mem_supported k _).mp hy hq
  simp only [left,right,Prod.snd_add,Prod.fst_add,Set.mem_inter_iff,Set.mem_setOf_eq]
  omega

def convertBasis (j : ℤ) : Common k j ≃ₗ[k] Finsupp.supported k k (eligible j) :=
  Finsupp.congr _ _ (identify j)

theorem read (j : ℤ) (x : Common k j) : (convertBasis k j x).val = forward k j x.val := by
  let e : Common k j ≃ₗ[k] (↥(left ∩ right j) →₀ k) := supportedEquivFinsupp _
  let f : Finsupp.supported k k (eligible j) ≃ₗ[k] (↥(eligible j) →₀ k) := supportedEquivFinsupp _
  obtain ⟨a,rfl⟩ := e.symm.surjective x
  change (f.symm (Finsupp.domLCongr (identify j) (e (e.symm a)))).val = _
  rw [e.apply_symm_apply]
  induction a using Finsupp.induction with
  | zero => simp
  | single_add p c a _ _ ih =>
    rw [map_add,map_add,map_add,Submodule.coe_add,Submodule.coe_add,map_add,ih,
      Finsupp.domLCongr_single]
    have h : (f.symm (single (identify j p) c)).val = single (original j p.val) c :=
      Finsupp.supportedEquivFinsupp_symm_single _ _ _
    have g : (e.symm (single p c)).val = single p.val c :=
      Finsupp.supportedEquivFinsupp_symm_single _ _ _
    rw [h,g,forward_single]

theorem compatible (j : ℤ) (x : Common k 0) (y : Common k j) :
    (convertBasis k j ⟨mul k x.val y.val,closed k x.property y.property⟩).val =
      mul k (convertBasis k 0 x).val (convertBasis k j y).val := by
  rw [read,read,read]
  exact forward_mul k x.property y.property

#print axioms compatible
end HigherReconstruction.ResidueDual.Node.Cech
