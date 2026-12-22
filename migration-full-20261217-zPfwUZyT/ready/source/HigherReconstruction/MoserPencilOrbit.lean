import HigherReconstruction.MoserPencil
import HigherReconstruction.MoserOrbitGlue
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# From genuine determinant charts and local flows to endpoint orbit equality

The regular parameter set is exactly a union of the charts from the
rectangular-matrix section construction. The local flow statement is a
separate input (for the analytic proof, apply the local holomorphic ODE
argument on each chart), as is connectedness of every cofinite open
subset of the parameter field. No global orbit relation is assumed.
-/

noncomputable section
namespace HigherReconstruction.Moser.Pencil

open Set Matrix Polynomial
open scoped Matrix

variable {k o i : Type*} [Field k] [Fintype o] [DecidableEq o] [Fintype i]

def goodSet (A : Matrix o i k[X]) : Set k :=
  {t | Function.Surjective (fun x : i → k => atParam A t *ᵥ x)}

theorem goodSet_union (A : Matrix o i k[X]) :
    goodSet A = ⋃ B : Matrix i o k, {t | (sectionDet A B).eval t ≠ 0} := by
  ext t
  constructor
  · intro ht
    obtain ⟨B,hB⟩ := rightInverse_of_surj (atParam A t) ht
    apply Set.mem_iUnion.mpr
    refine ⟨B,?_⟩
    change (sectionDet A B).eval t ≠ 0
    rw [eval_sectionDet, hB, Matrix.det_one]
    exact one_ne_zero
  · intro ht
    obtain ⟨B,hB⟩ := Set.mem_iUnion.mp ht
    exact surj_of_rightInverse (chartSection_right A B hB)

section Topological
variable [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]

omit [T1Space k] in
theorem eval_continuous (p : k[X]) : Continuous (fun t => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
      simpa only [Polynomial.eval_monomial] using
        (continuous_const.mul (continuous_id.pow n) :
          Continuous (fun t : k => a * t^n))

theorem goodSet_open (A : Matrix o i k[X]) : IsOpen (goodSet A) := by
  rw [goodSet_union]
  apply isOpen_iUnion
  intro B
  have hc : IsClosed ((fun t : k => (sectionDet A B).eval t) ⁻¹' {0}) :=
    IsClosed.preimage (eval_continuous (sectionDet A B)) isClosed_singleton
  exact hc.isOpen_compl

/-- A theorem at the level of the stated group action. In the application
loc comes from a holomorphic solution of ġ=−gD in the augmented jet
group, using the rational local sections computed in MoserPencil. -/
theorem affine_orbit_from_local_flow {G Z : Type*} [Group G] [MulAction G Z]
    (p : k → Z) (A₀ A₁ : Matrix o i k)
    (at₀ : Function.Surjective (fun x : i → k => A₀ *ᵥ x))
    (at₁ : Function.Surjective (fun x : i → k => A₁ *ᵥ x))
    (conn : ∀ E : Set k, E.Finite → IsPreconnected Eᶜ)
    (loc : ∀ (t : k) (B : Matrix i o k),
      (sectionDet (affine A₀ A₁) B).eval t ≠ 0 →
      ∃ V : Set k, IsOpen V ∧ t ∈ V ∧
        ∀ t' ∈ goodSet (affine A₀ A₁) ∩ V, ∃ g : G, g • p t = p t') :
    ∃ g : G, g • p 0 = p 1 := by
  let A := affine A₀ A₁
  have h0 : (0 : k) ∈ goodSet A := by
    change Function.Surjective (fun x : i → k => atParam A 0 *ᵥ x)
    simpa only [A, (affine_endpoints A₀ A₁).1] using at₀
  have h1 : (1 : k) ∈ goodSet A := by
    change Function.Surjective (fun x : i → k => atParam A 1 *ᵥ x)
    simpa only [A, (affine_endpoints A₀ A₁).2] using at₁
  obtain ⟨q, _, hsub, hfin⟩ := exception_finite A h0
  have hf : (goodSet A)ᶜ.Finite := hfin.subset hsub
  have hpc : IsPreconnected (goodSet A) := by simpa only [compl_compl] using conn _ hf
  apply glueLocalOrbit p (goodSet A) (goodSet_open A) hpc _ h0 h1
  intro t ht
  rw [goodSet_union] at ht
  obtain ⟨B,hB⟩ := Set.mem_iUnion.mp ht
  exact loc t B hB

#print axioms goodSet_union
#print axioms goodSet_open
#print axioms affine_orbit_from_local_flow

end Topological
end HigherReconstruction.Moser.Pencil
