import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Operations

/-!
# An essential embedded copy of the residue field and its socle
The residue map need not be chosen. The functional E→k is constructed from a basis.
-/
noncomputable section
namespace HigherReconstruction.Matlis
universe u
variable {k R N E : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]
  {I : Ideal R}



def Residue (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (I : Ideal R) : Prop := ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ I

def Killed (I : Ideal R) (x : E) : Prop := ∀ a ∈ I, a • x = 0

structure Seed (k : Type u) [Field k] (I : Ideal R) (E : Type u)
    [AddCommGroup E] [Module k E] [Module R E] where
  z : E
  nz : z ≠ 0
  ann : Killed I z
  essential : ∀ V : Submodule R E, V ≠ ⊥ → ∃ c : k, c ≠ 0 ∧ c • z ∈ V

namespace Seed
variable (s : Seed k I E)

omit [Algebra k R] [IsScalarTower k R E] in
theorem ell_exists : ∃ φ : E →ₗ[k] k, φ s.z = 1 := by
  classical
  let z := s.z
  let h : LinearIndepOn k id {z} := LinearIndepOn.singleton k s.nz
  let i : h.extend (Set.subset_univ _) :=
    ⟨z,Module.Basis.subset_extend h (Set.mem_singleton z)⟩
  let b := Module.Basis.extend h
  refine ⟨b.coord i,?_⟩
  have e : b i = s.z := Module.Basis.extend_apply_self h _
  rw [← e,Module.Basis.coord_apply,b.repr_self,Finsupp.single_eq_same]

def ell : E →ₗ[k] k := Classical.choose s.ell_exists

omit [Algebra k R] [IsScalarTower k R E] in
theorem ell_z : s.ell s.z = 1 := Classical.choose_spec s.ell_exists

theorem socle (res : Residue k I) {x : E} (hx : Killed I x) :
    ∃ c : k, c • s.z = x := by
  by_cases eq : x = 0
  · exact ⟨0,(zero_smul _ _).trans eq.symm⟩
  have ne : Submodule.span R {x} ≠ ⊥ := by
    intro e
    have h := Submodule.subset_span (R:=R) (Set.mem_singleton x)
    rw [e] at h
    exact eq ((Submodule.mem_bot R).mp h)
  obtain ⟨c,hc,mem⟩ := s.essential _ ne
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
  obtain ⟨t,ht⟩ := res a
  have e := hx _ ht
  rw [sub_smul,sub_eq_zero,ha,IsScalarTower.algebraMap_smul] at e
  have nt : t ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact smul_ne_zero hc s.nz e
  exact ⟨t⁻¹ * c,by rw [mul_smul,e,inv_smul_smul₀ nt]⟩

theorem detects (res : Residue k I) {x : E} (hx : Killed I x) (h : s.ell x = 0) : x = 0 := by
  obtain ⟨c,rfl⟩ := s.socle res hx
  rw [map_smul,ell_z,smul_eq_mul,mul_one] at h
  rw [h,zero_smul]

#print axioms ell
#print axioms detects
end Seed

def layer (I : Ideal R) (N : Type u) [AddCommGroup N] [Module R N] (n : ℕ) : Submodule R N where
  carrier := {x | Killed (I^n) x}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' := fun {x y} hx hy a ha => by rw [smul_add,hx a ha,hy a ha,add_zero]
  smul_mem' := fun c x hx a ha => by rw [smul_comm a c,hx a ha,smul_zero]

omit [Algebra k R] [Module k N] [IsScalarTower k R N] in
theorem layer_mono (I : Ideal R) (N : Type u) [AddCommGroup N] [Module R N] :
    Monotone (layer I N) :=
  fun _ _ h _ hx a ha => hx a (Ideal.pow_le_pow_right h ha)

omit [Algebra k R] [Module k N] [IsScalarTower k R N] in
theorem layer_zero {x : N} (hx : x ∈ layer I N 0) : x = 0 := by
  have e := hx 1 (by rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top)
  simpa using e

omit [Algebra k R] [Module k N] [IsScalarTower k R N] in
theorem layer_succ {n : ℕ} {x : N} (hx : x ∈ layer I N (n+1))
    {a : R} (ha : a ∈ I) : a • x ∈ layer I N n := by
  intro b hb
  rw [← mul_smul]
  exact hx _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hb ha)

def Torsion (I : Ideal R) (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  ∀ x : N, ∃ n, x ∈ layer I N n

#print axioms layer_succ
end HigherReconstruction.Matlis

