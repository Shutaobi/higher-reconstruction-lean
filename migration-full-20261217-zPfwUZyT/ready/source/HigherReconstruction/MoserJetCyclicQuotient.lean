import HigherReconstruction.MoserJetPointGroup

/-!
# The actual cyclic quotient of the truncated word algebra

Commutators are formed from two homogeneous jet tuples, with the
existing multiplication on those tuples. The span is not defined by
the kernel of a trace test. Instead, equality in the quotient is
proved equivalent to equality of all retained word traces.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k] {n : ℕ}

/-- Expose the existing jet product on the jet submodule, so that its
values can use the additive operations of that submodule. -/
def jProduct (P Q : JetVec k X n) : JetVec k X n := jMul P Q

/-- Use multiplication of actual jets, not arbitrary arrays of
polynomials with incompatible degree labels. -/
def jetComm (P Q : JetVec k X n) : JetVec k X n := jProduct P Q - jProduct Q P

def trueJetComms (k X : Type*) [Field k] (n : ℕ) : Submodule k (JetVec k X n) :=
  Submodule.span k {R | ∃ P Q : JetVec k X n, R = jetComm P Q}

theorem jetComm_mem (P Q : JetVec k X n) : jetComm P Q ∈ trueJetComms k X n :=
  Submodule.subset_span ⟨P,Q,rfl⟩

abbrev CyclicJet (k X : Type*) [Field k] (n : ℕ) :=
  JetVec k X n ⧸ trueJetComms k X n

def cyclicProj (k X : Type*) [Field k] (n : ℕ) : JetVec k X n →ₗ[k] CyclicJet k X n :=
  (trueJetComms k X n).mkQ

theorem cyclicProj_surj : Function.Surjective (cyclicProj k X n) :=
  (trueJetComms k X n).mkQ_surjective

def polyJetLin (k X : Type*) [Field k] (n : ℕ) : Poly k X →ₗ[k] JetVec k X n where
  toFun := polyJet n
  map_add' := polyJet_add n
  map_smul' := polyJet_smul n

@[simp] theorem polyJetLin_apply (p : Poly k X) :
    polyJetLin k X n p = polyJet n p := rfl

def traceSlot (i : Fin n) : JetVec k X n →ₗ[k] Cyc k X where
  toFun P := trace k X (P.val i)
  map_add' P Q := map_add _ _ _
  map_smul' a P := by
    change trace k X (a • P.val i) = a • trace k X (P.val i)
    exact map_smul _ _ _

theorem jetComm_trace_zero (P Q : JetVec k X n) (i : Fin n) :
    traceSlot i (jetComm P Q) = 0 := by
  change trace k X (multiply P.val Q.val i - multiply Q.val P.val i) = 0
  rw [map_sub, jet_trace_mul, sub_self]

theorem trueJetComms_trace {P : JetVec k X n} (h : P ∈ trueJetComms k X n) (i : Fin n) :
    trace k X (P.val i) = 0 := by
  have le : trueJetComms k X n ≤ LinearMap.ker (traceSlot i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U,V,rfl⟩
    exact LinearMap.mem_ker.mpr (jetComm_trace_zero U V i)
  change traceSlot i P = 0
  exact LinearMap.mem_ker.mp (le h)

theorem polyComms_project : comm k X ≤ (trueJetComms k X n).comap (polyJetLin k X n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,rfl⟩
  change polyJetLin k X n (word k (u ++ v) - word k (v ++ u)) ∈ trueJetComms k X n
  rw [map_sub, polyJetLin_apply, polyJetLin_apply, ← cat_word u v, ← cat_word v u,
    polyJet_cat, polyJet_cat]
  exact jetComm_mem (polyJet n (word k u)) (polyJet n (word k v))

/-- The true span is exactly the trace kernel, not just contained in
it. Flattening a finite tuple commutes with taking scalar traces;
one can then descend the actual polynomial commutator generators. -/
theorem trueJetComms_iff {P : JetVec k X n} :
    P ∈ trueJetComms k X n ↔ ∀ i : Fin n, trace k X (P.val i) = 0 := by
  constructor
  · exact trueJetComms_trace
  · intro h
    have ht : trace k X (flatten P) = 0 := by
      rw [flatten, map_sum]
      exact Finset.sum_eq_zero (fun i _ => h i)
    have hc : flatten P ∈ comm k X := (Submodule.Quotient.mk_eq_zero _).mp ht
    have e : polyJetLin k X n (flatten P) ∈ trueJetComms k X n :=
      polyComms_project hc
    rwa [polyJetLin_apply, polyJet_flat] at e

/-- Equality in the actual finite cyclic quotient is coefficientwise
cyclic equality, in all of the retained lengths, including length 0. -/
theorem cyclicProj_eq_iff (P Q : JetVec k X n) :
    cyclicProj k X n P = cyclicProj k X n Q ↔
      ∀ i : Fin n, trace k X (P.val i) = trace k X (Q.val i) := by
  rw [cyclicProj, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, trueJetComms_iff]
  change (∀ i : Fin n, traceSlot i (P-Q) = 0) ↔ ∀ i : Fin n, traceSlot i P = traceSlot i Q
  simp only [map_sub, sub_eq_zero]

/-- Audit against the previous ambient-array relation. On genuine
jets the true commutator span gives exactly that same test, although
its generators are required to belong to the correct algebra. -/
theorem true_and_array_comms (P : JetVec k X n) :
    P ∈ trueJetComms k X n ↔ P.val ∈ jetComms k X n := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem P h =>
      obtain ⟨U,V,rfl⟩ := h
      exact Submodule.subset_span ⟨U.val,V.val,rfl⟩
    | zero => exact (jetComms k X n).zero_mem
    | add P Q _ _ hp hq => exact (jetComms k X n).add_mem hp hq
    | smul a P _ hp => exact (jetComms k X n).smul_mem a hp
  · intro h
    exact trueJetComms_iff.mpr (jetComms_trace_zero h)

#print axioms jetComm_trace_zero
#print axioms polyComms_project
#print axioms trueJetComms_iff
#print axioms cyclicProj_eq_iff
#print axioms true_and_array_comms

end HigherReconstruction.Moser.InverseLimit

