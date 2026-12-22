import HigherReconstruction.PeifferNodeAdic
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! # The formal node really is the adic completion, hence flat -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open PowerSeries
universe u
variable {k : Type u} [Field k]
open AdicCompletion

theorem assemble_mul (f g : Seq k) :
    assemble (f*g) = assemble f * assemble g := by
  apply required
  intro n
  change Below n (incl k (f n * g n)) ((assemble f).val * (assemble g).val)
  rw [map_mul]
  exact (at_limit f n).mul (at_limit g n)

theorem glue_mul (x y : Complete k) : glue k (x*y) = glue k x * glue k y := by
  obtain ⟨f,rfl⟩ := mk_surjective (origin k) (cone k) x
  obtain ⟨g,rfl⟩ := mk_surjective (origin k) (cone k) y
  change glue k (AdicCompletion.mk (origin k) (cone k) (f*g)) = _
  rw [glue_mk,glue_mk,glue_mk,assemble_mul]

section
variable [NeZero (2:k)]
local instance coneAlgebra : Algebra (cone k) (Formal k) := (scalar k).toRingHom.toAlgebra

def completed (k : Type u) [Field k] [NeZero (2:k)] :
    Complete k ≃ₐ[cone k] Formal k where
  toEquiv := Equiv.ofBijective (glue k) glue_bijective
  map_add' x y := map_add (glue k) x y
  map_mul' := glue_mul
  commutes' c := glue_of c

theorem flat : Module.Flat (cone k) (Formal k) := by
  haveI := cone_noetherian k
  exact (Module.Flat.equiv_iff (completed k).toLinearEquiv).mp inferInstance

theorem image_scalar (x : cone k) : completed k (AdicCompletion.of (origin k) (cone k) x) =
    scalar k x := glue_of x

#print axioms image_scalar
#print axioms completed
#print axioms flat
end
end HigherReconstruction.ResidueDual.Node.Cech

