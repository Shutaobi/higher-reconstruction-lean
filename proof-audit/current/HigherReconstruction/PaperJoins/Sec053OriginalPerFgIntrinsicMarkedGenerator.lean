import HigherReconstruction.HHPeriodKernel
import HigherReconstruction.HHPeriodEnd
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Periodic.Cat

universe u v w

/-- Right scalar multiplication is by degree zero. In a finitely generated
total direct sum, every generator has finite support, and the union of
these supports contains every nonzero homogeneous component. Conversely
a finite list of finite component modules suffices. -/
theorem originalTotalRightFinite_support53 {R : Type u} [Ring R]
    {ι : Type v} (M : ι → Type w) [∀ i, AddCommGroup (M i)]
    [∀ i, Module Rᵐᵒᵖ (M i)] :
    Module.Finite Rᵐᵒᵖ (⨁ i, M i) ↔
      (∀ i, Module.Finite Rᵐᵒᵖ (M i)) ∧
      ∃ s : Finset ι, ∀ i, i ∉ s → Subsingleton (M i) := by
  classical
  constructor
  · intro h
    letI := h
    constructor
    · intro i
      apply Module.Finite.of_surjective (DirectSum.component Rᵐᵒᵖ ι M i)
      exact fun x => ⟨DirectSum.lof Rᵐᵒᵖ ι M i x, DirectSum.component.lof_self Rᵐᵒᵖ i x⟩
    · obtain ⟨g, hg⟩ := h.1
      let s : Finset ι := g.biUnion fun x => x.support
      refine ⟨s, fun i hi => ?_⟩
      let ev := DirectSum.component Rᵐᵒᵖ ι M i
      have kill : Submodule.span Rᵐᵒᵖ (g : Set (⨁ j, M j)) ≤ LinearMap.ker ev := by
        apply Submodule.span_le.mpr
        intro x hx
        change x i = 0
        apply DFinsupp.notMem_support_iff.mp
        exact fun mem => hi (Finset.mem_biUnion.mpr ⟨x, hx, mem⟩)
      rw [hg] at kill
      have allZero (x : M i) : x = 0 := by
        have hz := kill (show DFinsupp.single i x ∈
            (⊤ : Submodule Rᵐᵒᵖ (⨁ j, M j)) from Submodule.mem_top)
        change (DFinsupp.single i x : ⨁ j, M j) i = 0 at hz
        simpa only [DFinsupp.single_eq_same] using hz
      exact ⟨fun x y => (allZero x).trans (allZero y).symm⟩
  · rintro ⟨hfin, s, hs⟩
    letI : ∀ i : (↑s : Set ι), Module.Finite Rᵐᵒᵖ (M i.val) := fun i => hfin i.val
    apply Module.Finite.of_surjective (DirectSum.lmk Rᵐᵒᵖ ι M s)
    intro z
    refine ⟨fun i => z i.val, DFinsupp.ext fun i => ?_⟩
    change (DFinsupp.mk s (fun j => z j.val) : ⨁ n, M n) i = z i
    by_cases hi : i ∈ s
    · exact DFinsupp.mk_of_mem hi
    · exact (DFinsupp.mk_of_notMem hi).trans ((hs i hi).elim _ _)

/-- No assumption that any single degree, or the total graded module,
is finite-dimensional over the coefficient field. Upper boundedness
is needed for the lower bound alone to suffice. -/
theorem originalTotalRightFinite_below53 {R : Type u} [Ring R]
    (M : ℤ → Type w) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
    (above : ∃ b : ℤ, ∀ i, b < i → Subsingleton (M i)) :
    Module.Finite Rᵐᵒᵖ (⨁ i, M i) ↔
      (∀ i, Module.Finite Rᵐᵒᵖ (M i)) ∧
      ∃ a : ℤ, ∀ i, i < a → Subsingleton (M i) := by
  classical
  rw [originalTotalRightFinite_support53 (R := R) M]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s, hs⟩
    have lower : ∀ t : Finset ℤ, ∃ m : ℤ, ∀ i ∈ t, m ≤ i := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert j t _ ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨min m j, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hm _ hi)
    obtain ⟨m, hm⟩ := lower s
    exact ⟨m, fun i hi => hs i (fun hin => (not_lt_of_ge (hm i hin)) hi)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := above
    let s : Finset ℤ := (Finset.range ((b-a).toNat+1)).image (fun j : ℕ => a+(j : ℤ))
    refine ⟨s, fun i hi => ?_⟩
    by_cases il : i < a
    · exact ha i il
    · by_cases iu : b < i
      · exact hb i iu
      · apply False.elim
        apply hi
        exact Finset.mem_image.mpr ⟨(i-a).toNat, Finset.mem_range.mpr (by omega), by omega⟩
/-- The bridge uses the real graded Hom group of this Q and X. The variable
R below is the coefficient ring of a *given* action, not one discovered from
the k-linear structure. The application below will supply precomposition. -/
private theorem totalRightFinite_onRegular_iff53 {O : Type v}
    (C : Cat.{u} O) {Q X : O} (gen : C.Generator Q)
    {R : Type w} [Ring R] [∀ i : ℤ, Module Rᵐᵒᵖ (C.W Q X i)]
    (above : ∃ b : ℤ, ∀ i, b < i → Subsingleton (C.W Q X i)) :
    Module.Finite Rᵐᵒᵖ (⨁ i : ℤ, ↥(C.W Q X i)) ↔
      (∀ i : ℤ, Module.Finite Rᵐᵒᵖ (C.W Q X i)) ∧ C.Intrinsic X := by
  rw [originalTotalRightFinite_below53 (R := R) (fun i => ↥(C.W Q X i)) above,
    ← C.bounded_iff gen X]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a-1, fun i hi x hx => ?_⟩
    exact congrArg Subtype.val ((ha i (by omega)).elim
      (⟨x,hx⟩ : C.W Q X i) 0)
  · rintro ⟨a, ha⟩
    refine ⟨a+1, fun i hi => ⟨fun x y => Subtype.ext ?_⟩⟩
    exact (ha i (by omega) x.val x.property).trans (ha i (by omega) y.val y.property).symm
/-- Degree-zero endomorphisms of this object, not the ungraded ambient
endomorphism ring. Multiplication is the native function-composition order. -/
def originalH0EndRing53 {O : Type v} (C : Cat.{u} O) (Q : O) :
    Ring ↥(C.W Q Q 0) := by
  letI := C.endRing Q
  let S : Subring (C.Hom Q Q) := {
    carrier := (C.W Q Q 0 : Set (C.Hom Q Q))
    zero_mem' := (C.W Q Q 0).zero_mem
    one_mem' := C.one_mem Q
    add_mem' := fun ha hb => (C.W Q Q 0).add_mem ha hb
    neg_mem' := fun ha => (C.W Q Q 0).neg_mem ha
    mul_mem' := fun ha hb => C.mul_mem' hb ha (by omega) }
  change Ring ↥S
  infer_instance

/-- A degree-zero endomorphism of Q acts on its right in every
Hom^n(Q,X). With the category's first-a-then-b convention this is
C.mul a x. There is no opposite on the Hom factors themselves. -/
def originalH0Precomp53 {O : Type v} (C : Cat.{u} O) (Q X : O) (n : ℤ) :
    letI := originalH0EndRing53 C Q
    Module (↥(C.W Q Q 0))ᵐᵒᵖ ↥(C.W Q X n) := by
  letI := originalH0EndRing53 C Q
  exact {
    smul := fun a x => ⟨C.mul a.unop.val x.val,
      C.mul_mem' a.unop.property x.property (zero_add n)⟩
    one_smul := fun x => Subtype.ext (C.one_mul x.val)
    mul_smul := fun a b x => Subtype.ext (C.assoc a.unop.val b.unop.val x.val)
    zero_smul := fun x => Subtype.ext (C.zero_mul x.val)
    smul_zero := fun a => Subtype.ext (C.mul_zero a.unop.val)
    add_smul := fun a b x => Subtype.ext (C.add_mul a.unop.val b.unop.val x.val)
    smul_add := fun a x y => Subtype.ext (C.mul_add a.unop.val x.val y.val) }

/-- On the original mixed cycles the right action used in the predicate
is the induced dg product. This is not an action chosen on an unrelated
graded k-vector space. -/
theorem originalH0Precomp_cycles53 {k : Type u} [Field k] {O : Type v}
    {C : Cat.{u} O} [Enriched k C] (B : DG k C) {Q X : O} {n : ℤ}
    (a : B.chain.Cy Q Q 0) (z : B.chain.Cy Q X n) :
    letI : Ring ↥(C.W Q Q 0) := originalH0EndRing53 C Q
    letI : Module (↥(C.W Q Q 0))ᵐᵒᵖ ↥(C.W Q X n) := originalH0Precomp53 C Q X n
    let act : (↥(C.W Q Q 0))ᵐᵒᵖ → ↥(C.W Q X n) → ↥(C.W Q X n) := fun r m => r • m
    (act (MulOpposite.op (B.cohom Q Q 0 (B.chain.cls Q Q 0 a)))
      (B.cohom Q X n (B.chain.cls Q X n z))).val =
      (B.cohom Q X (0+n) (B.chain.cls Q X (0+n) (B.chain.mul a z))).val :=
  (B.mul a z).symm

/-- On the actual generator Q, with the canonical right action (by
precomposition), the upper-bounded total right cohomology is finite
iff all degrees are finite and the native quotient kernel accepts X. -/
theorem originalPerFg_intrinsic53 {O : Type v} (C : Cat.{u} O) {Q X : O}
    (gen : C.Generator Q) (above : ∃ b : ℤ, ∀ n, b < n → Subsingleton (C.W Q X n)) :
    letI := originalH0EndRing53 C Q
    letI : ∀ n : ℤ, Module (↥(C.W Q Q 0))ᵐᵒᵖ ↥(C.W Q X n) := originalH0Precomp53 C Q X
    Module.Finite (↥(C.W Q Q 0))ᵐᵒᵖ (⨁ n : ℤ, ↥(C.W Q X n)) ↔
      (∀ n : ℤ, Module.Finite (↥(C.W Q Q 0))ᵐᵒᵖ ↥(C.W Q X n)) ∧ C.Intrinsic X := by
  letI := originalH0EndRing53 C Q
  letI : ∀ n : ℤ, Module (↥(C.W Q Q 0))ᵐᵒᵖ ↥(C.W Q X n) := originalH0Precomp53 C Q X
  exact totalRightFinite_onRegular_iff53 (R := ↥(C.W Q Q 0)) C gen above

#print axioms originalTotalRightFinite_support53
#print axioms originalTotalRightFinite_below53
#print axioms originalH0EndRing53
#print axioms originalH0Precomp53
#print axioms originalH0Precomp_cycles53
#print axioms originalPerFg_intrinsic53
end HigherReconstruction.Periodic.Cat
