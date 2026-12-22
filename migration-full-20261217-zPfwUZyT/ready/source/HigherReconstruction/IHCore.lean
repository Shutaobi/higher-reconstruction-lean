import HigherReconstruction.PeifferMatlis
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Essential extensions of one prescribed residue vector inside a fixed module
-/
noncomputable section
namespace HigherReconstruction.Matlis.Hull
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 35000
variable {k R D : Type u} [Field k] [CommRing R] [Algebra k R] [AddCommGroup D] [Module R D]


/-- Every nonzero cyclic submodule must hit the specified vector. -/
def Core (z : D) (P : Submodule R D) : Prop :=
  z ∈ P ∧ ∀ x ∈ P, x ≠ 0 → ∃ r : R, r • x = z

theorem initial [IsLocalRing R] {z : D} (h : Killed (maximalIdeal R) z) :
    Core z (Submodule.span R {z}) := by
  refine ⟨Submodule.subset_span (Set.mem_singleton z),?_⟩
  intro x hx nz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  have u : IsUnit a := by
    by_contra nu
    exact nz (h a nu)
  obtain ⟨b,rfl⟩ := u
  exact ⟨↑(b⁻¹),by rw [←mul_smul,Units.inv_mul,one_smul]⟩

theorem maximal_core [IsLocalRing R] {z : D} (h : Killed (maximalIdeal R) z) :
    ∃ P : Submodule R D, Maximal (Core z) P := by
  obtain ⟨P,_,m⟩ := zorn_le_nonempty₀ {Q : Submodule R D | Core z Q}
    (by
      intro c hc chain Q hQ
      refine ⟨sSup c,⟨le_sSup hQ (hc hQ).1,?_⟩,fun L hL => le_sSup hL⟩
      intro x hx
      obtain ⟨L,hL,e⟩ := (Submodule.mem_sSup_of_directed ⟨Q,hQ⟩ chain.directedOn).mp hx
      exact (hc hL).2 x e)
    (Submodule.span R {z}) (initial h)
  exact ⟨P,m⟩

theorem maximal_disjoint (P : Submodule R D) :
    ∃ L : Submodule R D, Maximal (fun N => Disjoint N P) L := by
  obtain ⟨L,_,m⟩ := zorn_le_nonempty₀ {Q : Submodule R D | Disjoint Q P}
    (by
      intro c hc chain Q hQ
      refine ⟨sSup c,Submodule.disjoint_def.mpr ?_,fun N hN => le_sSup hN⟩
      intro x hx
      obtain ⟨N,hN,e⟩ := (Submodule.mem_sSup_of_directed ⟨Q,hQ⟩ chain.directedOn).mp hx
      exact Submodule.disjoint_def.mp (hc hN) x e)
    ⊥ disjoint_bot_left
  exact ⟨L,m⟩

#print axioms initial
#print axioms maximal_core
#print axioms maximal_disjoint

end HigherReconstruction.Matlis.Hull

