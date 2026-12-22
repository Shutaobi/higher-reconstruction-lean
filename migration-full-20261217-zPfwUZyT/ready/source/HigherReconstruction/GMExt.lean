import Mathlib.LinearAlgebra.Dual.Defs
import HigherReconstruction.FEMove
import HigherReconstruction.FDStrict

/-!
# Positive Ext computed by finite free syzygies and actual cokernels
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]



/-- The exact morphism whose cokernel computes Ext¹(M,R)
for a free presentation e : 0 → N → F → M → 0. -/
abbrev obstruction (e : Slice R N F M) :=
  Module.Dual R N ⧸ LinearMap.range e.i.dualMap

theorem zero_iff (e : Slice R N F M) :
    Subsingleton (obstruction e) ↔ Function.Surjective e.i.dualMap := by
  constructor
  · intro h f
    have hz : (Submodule.Quotient.mk f : obstruction e) = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  · intro h
    refine ⟨fun x y => ?_⟩
    obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨g,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h f) |>.trans
      ((Submodule.Quotient.mk_eq_zero _).mpr (h g)).symm

/-- Dualizing a presentation is exact when this concrete cokernel vanishes. -/
def dual (e : Slice R N F M) (h : Subsingleton (obstruction e)) :
    Slice R (Module.Dual R M) (Module.Dual R F) (Module.Dual R N) where
  i := e.p.dualMap
  p := e.i.dualMap
  inj := by
    intro f g eq
    apply LinearMap.ext
    intro t
    obtain ⟨x,rfl⟩ := e.onto t
    exact LinearMap.congr_fun eq x
  onto := (zero_iff e).mp h
  exactness := by
    intro f
    constructor
    · intro hf
      obtain ⟨g,hg⟩ := e.descend f (fun n => LinearMap.congr_fun hf n)
      exact ⟨g,LinearMap.ext hg⟩
    · rintro ⟨g,rfl⟩
      apply LinearMap.ext
      intro t
      exact (congrArg g (e.zero t)).trans (map_zero _)

variable (R M) [Module.Finite R M]

def size : ℕ := (Module.Finite.exists_fin' R M).choose

def proj : (Fin (size R M) → R) →ₗ[R] M := (Module.Finite.exists_fin' R M).choose_spec.choose

def presentation : Slice R (LinearMap.ker (proj R M)) (Fin (size R M) → R) M :=
  cover (proj R M) (Module.Finite.exists_fin' R M).choose_spec.choose_spec

/-- Homological degree n+1: take n syzygies and then the restriction
cokernel. Each syzygy uses an actual finite free cover. -/
def positive (R : Type u) [CommRing R] [IsNoetherianRing R] :
    ℕ → (M : Type u) → [AddCommGroup M] → [Module R M] → [Module.Finite R M] → Type u
  | 0, M, _, _, _ => obstruction (presentation R M)
  | n+1, M, _, _, _ => positive R n (LinearMap.ker (proj R M))

#print axioms zero_iff
#print axioms dual
#print axioms positive

end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace

