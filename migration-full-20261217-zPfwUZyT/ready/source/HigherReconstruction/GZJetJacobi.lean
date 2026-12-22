
import HigherReconstruction.GZJetPathIdeal
import HigherReconstruction.GZSandwichGammaImage
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi Moser
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) (gamma q)) (W : Moser.Series k J)
variable (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)

include rev

theorem grad_eq (a : J) :
    E.d (atom (q.dst a) [reverse a]) = gradient q W a := by
  have h : atom (k:=k) (q:=gamma q) (q.dst a) [reverse a] = single (q:=q) (q.dst a) [reverse a] := by
    funext p
    by_cases h : p.start = q.dst a ∧ p.arrows = [reverse a] <;> simp [atom,single,h]
  rw [h]
  exact funext (rev a)

theorem gradient_zero (a : J) : homogeneous 0 (gradient q W a) := by
  rw [← grad_eq E W rev]
  exact E.grade (-1) _ (atom_grade (q.dst a) [reverse a])

theorem gradient_in_boundary (a : J) : degreeProjection 0 (gradient q W a) ∈ boundariesZero E := by
  refine ⟨degreeProjection (-1) (atom (q.dst a) [reverse a]),?_⟩
  change degreeProjection 0 (E.d (extendLinear (-1)
    (degreeProjection (-1) (atom (q.dst a) [reverse a])))) = _
  have g : homogeneous (-1) (atom (k:=k) (q:=gamma q) (q.dst a) [reverse a]) :=
    atom_grade (q.dst a) [reverse a]
  rw [extend_project (-1) g,grad_eq E W rev]

/-- The literal marked degree-zero Jacobi relations, characterized as the least
closed two-sided ideal containing the original cyclic gradient generators. -/
theorem boundary_least_closed_ideal (J0 : Submodule k (ZeroArray k (gamma q)))
    (Jtwo : zeroBilin.Two J0)
    (closed : @IsClosed _ (JetQuotient.sourceTopology k (PathDegree (gamma q) 0)) (J0 : Set _))
    (grad : ∀ a, degreeProjection 0 (gradient q W a) ∈ J0) :
    boundariesZero E ≤ J0 := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  have hc : IsClosed (J0 : Set (ZeroArray k (gamma q))) := (JetQuotient.source_is_pi (k:=k) (S:=PathDegree (gamma q) 0)) ▸ closed
  have hb : (boundariesZero E : Set (ZeroArray k (gamma q))) =
      closure (Set.range (fun x : PathDegree (gamma q) (-1) →₀ k =>
        ∑ p ∈ x.support, x p • (fun z : PathDegree (gamma q) 0 => gradientSandwich W p z.val))) :=
    gamma_boundary_closure W E rev
  intro x hx
  have hx' : x ∈ closure (Set.range (fun x : PathDegree (gamma q) (-1) →₀ k =>
      ∑ p ∈ x.support, x p • (fun z : PathDegree (gamma q) 0 => gradientSandwich W p z.val))) := hb ▸ hx
  refine closure_minimal (fun _ hx => ?_) hc hx'
  · obtain ⟨f,rfl⟩ := hx
    apply Submodule.sum_mem
    intro p hp
    apply Submodule.smul_mem
    let b := gradientSplit p
    have hl : homogeneous 0 (atom (k:=k) (q:=gamma q) p.val.start b.left) := by
      simpa [b.leftZero] using (atom_grade (k:=k) (q:=gamma q) p.val.start b.left)
    have hr : homogeneous 0 (atom (k:=k) (q:=gamma q) (q.src b.a) b.right) := by
      simpa [b.rightZero] using (atom_grade (k:=k) (q:=gamma q) (q.src b.a) b.right)
    have H := Jtwo.left (degreeProjection 0 (atom p.val.start b.left))
      _ (Jtwo.right _ (degreeProjection 0 (atom (q.src b.a) b.right)) (grad b.a))
    change zeroMul (degreeProjection 0 (atom p.val.start b.left))
      (zeroMul (degreeProjection 0 (gradient q W b.a)) (degreeProjection 0 (atom (q.src b.a) b.right))) ∈ J0 at H
    rw [zeroMul,extend_mul,extend_project 0 hl,extend_project 0 (gradient_zero E W rev b.a),extend_project 0 hr] at H
    exact H

theorem jacobi_characterization :
    (zeroBilin (k:=k) (q:=gamma q)).Two (boundariesZero E) ∧
    @IsClosed _ (JetQuotient.sourceTopology k (PathDegree (gamma q) 0)) (boundariesZero E : Set _) ∧
    (∀ a, degreeProjection 0 (gradient q W a) ∈ boundariesZero E) ∧
    ∀ J0 : Submodule k (ZeroArray k (gamma q)), zeroBilin.Two J0 →
      @IsClosed _ (JetQuotient.sourceTopology k (PathDegree (gamma q) 0)) (J0 : Set _) →
      (∀ a, degreeProjection 0 (gradient q W a) ∈ J0) → boundariesZero E ≤ J0 :=
  ⟨boundaryIdeal E,boundaryZero_closed E,gradient_in_boundary E W rev,boundary_least_closed_ideal E W rev⟩

#print axioms jacobi_characterization
end HigherReconstruction.PCDual.GZ.Literal

