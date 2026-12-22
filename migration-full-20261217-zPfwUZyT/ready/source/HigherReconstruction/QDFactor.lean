import HigherReconstruction.PDMultiplicative

/-!
# Continuous duality for individual h-edges

A homogeneous functional annihilating the kernel factors through the
next word space by a homogeneous functional, even with no finiteness
on the dimension of a word space.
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

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}


theorem factor_functional (f : V →ₗ[k] W) (l : Dual k V)
    (h : ∀ x, f x = 0 → l x = 0) : ∃ m : Dual k W, transpose f m = l := by
  obtain ⟨t,ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨m,hm⟩ := (l.comp t).exists_extend
  refine ⟨m,?_⟩
  apply LinearMap.ext;intro x
  have he : m (f x) = l (t (f.rangeRestrict x)) := LinearMap.congr_fun hm (f.rangeRestrict x)
  rw [transpose_apply,he,←sub_eq_zero,← map_sub]
  apply h
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun ht (f.rangeRestrict x))

namespace Edge
variable (f : Edge A B)

theorem proj_comm (n : ℤ) (x : V) :
    B.proj (n-1) (f.e x) = f.e (A.proj n x) := by
  refine A.generate (fun z => B.proj (n-1) (f.e z) = f.e (A.proj n z))
    (by simp) (fun _ _ p q => by simp only [map_add,p,q]) ?_ x
  intro j v hv
  by_cases hj : j=n
  · subst j;rw [B.proj_same (f.shift hv),A.proj_same hv]
  · rw [B.proj_ne (f.shift hv) (show j-1 ≠ n-1 by omega),A.proj_ne hv hj,map_zero]

theorem factor {n : ℤ} {l : Dual k V} (hl : l∈A.pc.C n) (h : ∀ x, f.e x = 0 → l x = 0) :
    ∃ m ∈ B.pc.C (n-1), transpose f.e m = l := by
  obtain ⟨m,hm⟩ := factor_functional f.e l h
  refine ⟨_,B.restrict_mem (n-1) m,?_⟩
  apply LinearMap.ext;intro x
  rw [transpose_apply,transpose_apply,f.proj_comm]
  exact (LinearMap.congr_fun hm _).trans (A.pc_mem.mp hl x).symm

#print axioms factor
end Edge
end HigherReconstruction.PCDual

