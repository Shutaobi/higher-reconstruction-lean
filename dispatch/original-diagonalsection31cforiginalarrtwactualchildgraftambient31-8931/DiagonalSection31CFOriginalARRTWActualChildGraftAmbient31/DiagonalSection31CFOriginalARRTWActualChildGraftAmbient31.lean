import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleGerm31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGraftStep31

/-! Ambient smoothness of the actual inverse graft pair on a furnished
native chart. Its center is the arithmetic mean of the very same
parent label evaluations; the radial component is the previously
proved nonvanishing-child-gap quotient. Neither component is an
assumed different corner coordinate and zero scale is allowed. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem cf31ARRTWNativeInverseCenterSum31 {k : WithTop ℕ∞} {J : Type*}
    (f : J → E → ℝ) (F : Finset J) (N : Set E)
    (h : ∀ i ∈ F, ContDiffOn ℝ k (f i) N) :
    ContDiffOn ℝ k (fun x => ∑ i ∈ F, f i x) N := by
  classical
  revert h
  induction F using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using (contDiffOn_const : ContDiffOn ℝ k (fun _ : E => (0:ℝ)) N)
  | @insert i F hi ih =>
    intro h
    have h' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self i F)).add h'

theorem cf31ARRTWActualChildGraftStep_ambient31 {k : WithTop ℕ∞}
    (B S : CF31ARRTWRetainedSubset31 b n) (hSB : S.val ⊆ B.val)
    (P : ↥B.val → E → ℝ × ℝ) (Q : ↥S.val → E → ℝ × ℝ)
    (N : Set E) (hN : IsOpen N) (y₀ : E) (hyN : y₀ ∈ N)
    (hP : ∀ i, ContDiffOn ℝ k (P i) N) (hQ : ∀ i, ContDiffOn ℝ k (Q i) N)
    (A : Set E) (w : E → CF31ARRTWEllipsoidProduct31 b n)
    (hyA : y₀ ∈ A)
    (hw : ∀ y ∈ A, w y ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (readP : ∀ y ∈ A, ∀ i, P i y = (w y B).val i)
    (readQ : ∀ y ∈ A, ∀ i, Q i y = (w y S).val i) :
    ∃ (O : Set E) (a : E → CF31MagnifyingStep), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      ContDiffOn ℝ k a O ∧ ∀ y ∈ O ∩ A, a y = cf31ARRTWActualChildGraftStep31 (w y) B S hSB := by
  obtain ⟨O,R,hO,hyO,hsub,hR,hread⟩ :=
    cf31ARRTWActualChildScale_ambientGerm31 B S hSB P Q N hN y₀ hyN hP hQ A w hyA hw readP readQ
  let p (y : E) (i : ↥S.val) := P ⟨i.val,hSB i.property⟩ y
  let F : Finset (↥S.val) := Finset.univ
  let c (y : E) := cf31ARRTWClusterCenter31 F (p y)
  have h₁ : ContDiffOn ℝ k (fun y => (c y).1) N :=
    (cf31ARRTWNativeInverseCenterSum31 (fun i y => (p y i).1) F N
      (fun i _ => (hP ⟨i.val,hSB i.property⟩).fst)).div_const _
  have h₂ : ContDiffOn ℝ k (fun y => (c y).2) N :=
    (cf31ARRTWNativeInverseCenterSum31 (fun i y => (p y i).2) F N
      (fun i _ => (hP ⟨i.val,hSB i.property⟩).snd)).div_const _
  have hc : ContDiffOn ℝ k c O := (h₁.prodMk h₂).mono hsub
  refine ⟨O,fun y => (c y,R y),hO,hyO,hsub,hc.prodMk hR,?_⟩
  intro y hy
  have e : p y = cf31ARRTWActualChildInParent31 B S hSB (w y) :=
    funext (fun i => readP y hy.2 ⟨i.val,hSB i.property⟩)
  exact Prod.ext (congrArg (cf31ARRTWClusterCenter31 F) e) (hread y hy)

#print axioms cf31ARRTWActualChildGraftStep_ambient31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
