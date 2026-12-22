import HigherReconstruction.PaperJoins.Sec081D5CovariantZero
import HigherReconstruction.GKExtended
import Mathlib.RingTheory.TensorProduct.Basic

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer
open Edge Vanish
open scoped TensorProduct
universe u

private def scaledImageDiagram22
    {H K B C : Type u} [CommRing H] [Field K] [Ring B] [Algebra H B]
    [Ring C] [Algebra H C] [Algebra K C] {b : Weyl.Vec H}
    (T : Extending.Extended b B) (f : B →ₐ[H] C) (t : K)
    (origin : ∀ i, algebraMap H C (b i) = 0) : Extending.Extended b C := by
  have fs (r : H) (x : B) : f (r • x) = r • f x := f.toLinearMap.map_smul r x
  have scalar2 (x y : C) : (t • x) * (t • y) = (t*t) • (x*y) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have kills (r : H) (hr : algebraMap H C r = 0) (x : B) : f (r • x) = 0 :=
    (fs r x).trans (by rw [Algebra.smul_def, hr, zero_mul])
  have a0 : f T.U * f T.Z = 0 := by
    simpa only [map_mul] using
      (congrArg f T.extra).trans (kills _ (by simp [origin]) _)
  have a1 : f (T.X u₁) * f (T.X v₁) = 0 := by
    simpa only [map_mul] using
      (congrArg f T.first).trans (kills _ (by simp [origin]) _)
  have a2 : f (T.X u₂) * f (T.X v₂) -
      f (T.X v₁) * f (T.X u₁) - f T.Z * f T.U = 0 := by
    simpa only [map_sub, map_mul] using
      (congrArg f T.second).trans (kills _ (by simp [origin]) _)
  have a3 : f (T.X Edge.plus) * f (T.X qplus) +
      f (T.X Edge.minus) * f (T.X qminus) - f (T.X v₂) * f (T.X u₂) = 0 := by
    simpa only [map_sub, map_add, map_mul] using
      (congrArg f T.fork).trans (kills _ (by simp [origin]) _)
  have a4 : f (T.X qplus) * f (T.X Edge.plus) = 0 := by
    simpa only [map_mul] using
      (congrArg f T.pos).trans (kills _ (by simp [origin]) _)
  have a5 : f (T.X qminus) * f (T.X Edge.minus) = 0 := by
    simpa only [map_mul] using
      (congrArg f T.neg).trans (kills _ (by simp [origin]) _)
  refine {
    E := fun i => f (T.E i)
    X := fun i => t • f (T.X i)
    U := t • f T.U
    Z := t • f T.Z
    ortho := ?_
    source := ?_
    target := ?_
    sourceU := ?_
    targetU := ?_
    sourceZ := ?_
    targetZ := ?_
    extra := ?_
    first := ?_
    second := ?_
    fork := ?_
    pos := ?_
    neg := ?_
    one := ?_ }
  · intro i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, ← map_mul, T.ortho, if_pos rfl]
    · rw [if_neg h, ← map_mul, T.ortho, if_neg h, map_zero]
  · intro a
    rw [mul_smul_comm, ← map_mul, T.source]
  · intro a
    rw [smul_mul_assoc, ← map_mul, T.target]
  · rw [mul_smul_comm, ← map_mul, T.sourceU]
  · rw [smul_mul_assoc, ← map_mul, T.targetU]
  · rw [mul_smul_comm, ← map_mul, T.sourceZ]
  · rw [smul_mul_assoc, ← map_mul, T.targetZ]
  · rw [scalar2, a0, smul_zero]
    simp [Algebra.smul_def, origin]
  · rw [scalar2, a1, smul_zero]
    simp [Algebra.smul_def, origin]
  · simp only [scalar2, ← smul_sub, a2, smul_zero]
    simp [Algebra.smul_def, origin]
  · simp only [scalar2, ← smul_add, ← smul_sub, a3, smul_zero]
    simp [Algebra.smul_def, origin]
  · rw [scalar2, a4, smul_zero]
    simp [Algebra.smul_def, origin]
  · rw [scalar2, a5, smul_zero]
    simp [Algebra.smul_def, origin]
  · simpa only [map_add, map_one] using congrArg f T.one

/-- The true arrow dilation on the Cartan-zero algebra, not a claim that its
positive-arrow kernel is nilpotent before taking the central closed fibre. -/
theorem originalClosedArrowScaling22
    {K Γ : Type u} [Field K] [Algebra (Cartan K) K] [Ring Γ] [Algebra (Cartan K) Γ]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    (initial : Extending.Universal T)
    (origin : ∀ i : Fin 5, algebraMap (Cartan K) K (MvPolynomial.X i) = 0)
    (t : K) :
    ∃ F : (K ⊗[Cartan K] Γ) →ₐ[K] (K ⊗[Cartan K] Γ),
      (∀ i, F ((1 : K) ⊗ₜ[Cartan K] T.E i) = (1 : K) ⊗ₜ[Cartan K] T.E i) ∧
      (∀ a, F ((1 : K) ⊗ₜ[Cartan K] T.X a) = t • ((1 : K) ⊗ₜ[Cartan K] T.X a)) ∧
      F ((1 : K) ⊗ₜ[Cartan K] T.U) = t • ((1 : K) ⊗ₜ[Cartan K] T.U) ∧
      F ((1 : K) ⊗ₜ[Cartan K] T.Z) = t • ((1 : K) ⊗ₜ[Cartan K] T.Z) := by
  let A := K ⊗[Cartan K] Γ
  let inc : Γ →ₐ[Cartan K] A := Algebra.TensorProduct.includeRight
  have za (i : Fin 5) : algebraMap (Cartan K) A (MvPolynomial.X i) = 0 := by
    rw [IsScalarTower.algebraMap_apply (Cartan K) K A, origin, map_zero]
  let H := scaledImageDiagram22 T inc t za
  obtain ⟨p,hp,_⟩ := initial H
  let F : A →ₐ[K] A := Algebra.TensorProduct.lift (Algebra.ofId K A) p
    (fun r y => Algebra.commutes r (p y))
  have FR (x : Γ) : F ((1 : K) ⊗ₜ[Cartan K] x) = p x := by
    change algebraMap K A 1 * p x = p x
    rw [map_one, one_mul]
  exact ⟨F, fun i => (FR _).trans (hp.1 i), fun a => (FR _).trans (hp.2.1 a),
    (FR _).trans hp.2.2.1, (FR _).trans hp.2.2.2⟩

#print axioms originalClosedArrowScaling22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
end
