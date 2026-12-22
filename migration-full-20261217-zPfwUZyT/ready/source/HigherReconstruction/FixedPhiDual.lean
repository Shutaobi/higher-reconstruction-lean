import HigherReconstruction.FixedPhi
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The endomorphism calculation in Proposition 5.1

Take the residue-pairing identification ω_A ≅ Hom_O(Ā,O), O=k[[t]],
and a finite O-basis of Ā as inputs. This file checks the remaining
finite-free biduality, opposite-side conventions, and centre argument.
No local duality or existence of a parameter is asserted in this file.
-/

namespace HigherReconstruction.FixedPhi

variable {k D B N O R ι : Type*} [Field k] [CommRing D]
    [Ring B] [Algebra k B] [AddCommGroup N] [Module k N] [Module D N]
    [CommRing O] [Ring R] [Algebra O R] [Module O N] [Fintype ι]
    {b : Actions k D B N}

/-- In the application B is the ordinary algebra A, N is ω_A, R is Ā,
D is Z(Ā), q is the quotient map, and ι is a finite basis index.
The two adjunction formulas display the reversal of left and right. -/
structure DualFrame (b : Actions k D B N) (O R ι : Type*)
    [CommRing O] [Ring R] [Algebra O R] [Module O N] where
  q : B →+* R
  onto : Function.Surjective q
  centre : D ≃+* Subring.center R
  parameter : O →+* B
  parameter_action : ∀ (o : O) n, b.left (parameter o) n = o • n
  basis : Module.Basis ι O R
  dual : N ≃ₗ[O] (R →ₗ[O] O)
  left : ∀ x n t, dual (b.left x n) t = dual n (t * q x)
  right : ∀ n x t, dual (b.right n x) t = dual n (q x * t)
  central : ∀ d n t, dual (d • n) t = dual n (t * (centre d).val)

namespace DualFrame

variable (F : DualFrame b O R ι)
include F

omit [Fintype ι] in
theorem separates {x y : R} (h : ∀ n, F.dual n x = F.dual n y) : x = y := by
  apply F.basis.repr.injective
  apply Finsupp.ext
  intro i
  simpa only [LinearEquiv.apply_symm_apply, Module.Basis.coord_apply] using
    h (F.dual.symm (F.basis.coord i))

/-- Dual-basis expansion, without a finite-dimensionality hypothesis over k. -/
theorem coordinates (n : N) :
    (∑ i, F.dual n (F.basis i) • F.dual.symm (F.basis.coord i)) = n := by
  apply F.dual.injective
  apply LinearMap.ext
  intro t
  rw [map_sum, LinearMap.sum_apply]
  calc
    _ = ∑ i, F.basis.repr t i • F.dual n (F.basis i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, LinearMap.smul_apply, LinearEquiv.apply_symm_apply,
        Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = _ := by
      have h := congrArg (F.dual n) (F.basis.sum_repr t)
      simpa only [map_sum, map_smul] using h

/-- The O-linear adjoint evaluated on a vector. -/
noncomputable def adjoint (f : N →ₗ[O] N) (t : R) : R :=
  ∑ i, F.dual (f (F.dual.symm (F.basis.coord i))) t • F.basis i

theorem adjoint_spec (f : N →ₗ[O] N) (n : N) (t : R) :
    F.dual n (F.adjoint f t) = F.dual (f n) t := by
  unfold adjoint
  rw [map_sum]
  calc
    _ = ∑ i, F.dual n (F.basis i) • F.dual (f (F.dual.symm (F.basis.coord i))) t := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = _ := by
      have h := congrArg (fun z ↦ F.dual (f z) t) (F.coordinates n)
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using h

theorem adjoint_mul_right (f : N →ₗ[O] N)
    (hl : ∀ x n, f (b.left x n) = b.left x (f n)) (t z : R) :
    F.adjoint f (t * z) = F.adjoint f t * z := by
  obtain ⟨x, rfl⟩ := F.onto z
  apply F.separates
  intro n
  rw [F.adjoint_spec, ← F.left, ← hl, ← F.adjoint_spec, F.left]

theorem adjoint_mul_left (f : N →ₗ[O] N)
    (hr : ∀ n x, f (b.right n x) = b.right (f n) x) (t z : R) :
    F.adjoint f (z * t) = z * F.adjoint f t := by
  obtain ⟨x, rfl⟩ := F.onto z
  apply F.separates
  intro n
  rw [F.adjoint_spec, ← F.right, ← hr, ← F.adjoint_spec, F.right]

omit [Fintype ι] in
theorem faithful (d e : D) (h : ∀ n : N, d • n = e • n) : d = e := by
  apply F.centre.injective
  apply Subtype.ext
  apply F.separates
  intro n
  have he := congrArg (fun z ↦ F.dual z 1) (h n)
  simpa only [F.central, one_mul] using he

/-- Both bimodule actions are used: the adjoint is multiplication by its
value at 1, and the same value commutes with all of Ā. -/
theorem unique_scalar (f : N →+ N)
    (hl : ∀ x n, f (b.left x n) = b.left x (f n))
    (hr : ∀ n x, f (b.right n x) = b.right (f n) x) :
    ∃! d : D, ∀ n : N, f n = d • n := by
  let g : N →ₗ[O] N := {
    toAddHom := f
    map_smul' := by
      intro o n
      change f (o • n) = o • f n
      rw [← F.parameter_action, hl, F.parameter_action]
  }
  have left (z : R) : F.adjoint g z = z * F.adjoint g 1 := by
    simpa only [mul_one] using F.adjoint_mul_left g hr 1 z
  have right (z : R) : F.adjoint g z = F.adjoint g 1 * z := by
    simpa only [one_mul] using F.adjoint_mul_right g hl 1 z
  have central : F.adjoint g 1 ∈ Subring.center R :=
    Subring.mem_center_iff.mpr (fun z ↦ (left z).symm.trans (right z))
  obtain ⟨d, hd⟩ := F.centre.surjective ⟨F.adjoint g 1, central⟩
  have main (n : N) : f n = d • n := by
    apply F.dual.injective
    apply LinearMap.ext
    intro t
    change F.dual (g n) t = F.dual (d • n) t
    rw [← F.adjoint_spec, left, F.central, hd]
  exact ⟨d, main, fun e he ↦ F.faithful e d (fun n ↦ (he n).symm.trans (main n))⟩

/-- The exact scalar hypothesis consumed by the two-term model proof. -/
theorem endScalars : EndScalars b := by
  intro f _ hl hr
  exact (F.unique_scalar f hl hr).exists

end DualFrame

#print axioms DualFrame.adjoint_spec
#print axioms DualFrame.unique_scalar
#print axioms DualFrame.endScalars

end HigherReconstruction.FixedPhi
