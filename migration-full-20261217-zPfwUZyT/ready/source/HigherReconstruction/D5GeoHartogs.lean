import HigherReconstruction.D5GeoRegularPair
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Extension across the singular section without abstract Hartogs

A compatible pair of fractions in a reflexive module comes from
one section. Evaluation against the dual reduces the divisibility
test to the explicit regular pair. No local-to-global theorem on
reflexive sheaves is a hypothesis of this argument.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry


namespace RegularPair
open Module
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [IsReflexive R P] {a b : R} (h : RegularPair a b)

include h

theorem smul_cancel (m : ℕ) : Function.Injective (fun x : P => a^m • x) := by
  intro x y e
  apply (bijective_dual_eval R P).1
  apply LinearMap.ext
  intro φ
  apply h.power_cancel m
  have t := congrArg φ e
  simpa only [map_smul,smul_eq_mul,Dual.eval_apply] using t

theorem fill (m n : ℕ) (x y : P) (e : b^n • x = a^m • y) :
    ∃ z : P, x = a^m • z := by
  have values (φ : Module.Dual R P) : ∃ r : R, φ x = a^m * r := by
    apply h.divides m n
    refine ⟨φ y,?_⟩
    simpa only [map_smul,smul_eq_mul] using congrArg φ e
  choose q hq using values
  let Q : Module.Dual R (Module.Dual R P) := {
    toFun := q
    map_add' := by
      intro φ ψ
      apply h.power_cancel m
      change a^m * q (φ + ψ) = a^m * (q φ + q ψ)
      rw [mul_add,← hq,← hq,← hq]
      rfl
    map_smul' := by
      intro r φ
      apply h.power_cancel m
      change a^m * q (r • φ) = a^m * (r * q φ)
      rw [mul_left_comm,← hq,← hq]
      rfl
  }
  obtain ⟨z,hz⟩ := (bijective_dual_eval R P).2 Q
  refine ⟨z,(bijective_dual_eval R P).1 ?_⟩
  apply LinearMap.ext
  intro φ
  have eq : φ z = q φ := DFunLike.congr_fun hz φ
  rw [Dual.eval_apply,Dual.eval_apply,map_smul,eq,smul_eq_mul,hq]

theorem glue (m n : ℕ) (x y : P) (e : b^n • x = a^m • y) :
    ∃! z : P, x = a^m • z ∧ y = b^n • z := by
  obtain ⟨z,hz⟩ := h.fill m n x y e
  refine ⟨z,⟨hz,?_⟩,fun u hu => h.smul_cancel m (hu.1.symm.trans hz)⟩
  apply h.smul_cancel m
  change a^m • y = a^m • b^n • z
  rw [← e,hz,smul_comm]

end RegularPair

end HigherReconstruction.D5Contact.Formal.Geometry
