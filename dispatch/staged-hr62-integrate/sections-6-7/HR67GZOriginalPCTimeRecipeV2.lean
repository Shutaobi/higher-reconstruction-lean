import HigherReconstruction.HR67GZOriginalTimeWords

/-! VdB §10.3 (10.7) on the original PC source with its given free
mark. This is before any quotient by that vertex. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators
universe u
section General
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

/-- Eq. (10.7) split at the two actual endpoints of the doubled arrow. -/
def originalTimeProduct (i : I) (a : J) : (gamma q).Path → k :=
  (if q.src a = i then prod (atom (q:=gamma q) (q.src a) [original a])
    (atom (q.dst a) [reverse a]) else 0) -
    (if q.dst a = i then prod (atom (q:=gamma q) (q.dst a) [reverse a])
      (atom (q.src a) [original a]) else 0)

theorem originalTimeTerm_products (i : I) (a : J) :
    originalTimeTerm (k:=k) q i a = originalTimeProduct (k:=k) q i a := by
  have hf : prod (atom (k:=k) (q:=gamma q) (q.src a) [original a])
      (atom (q.dst a) [reverse a]) = atom (q.src a) [original a, reverse a] :=
    atom_cons (q:=gamma q) (q.src a) (original a) [reverse a] ⟨rfl, rfl, trivial⟩
  have hg : prod (atom (k:=k) (q:=gamma q) (q.dst a) [reverse a])
      (atom (q.src a) [original a]) = atom (q.dst a) [reverse a, original a] :=
    atom_cons (q:=gamma q) (q.dst a) (reverse a) [original a] ⟨rfl, rfl, trivial⟩
  unfold originalTimeTerm originalTimeProduct
  rw [hf, hg]
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases h : q.src a = i
    · rw [if_pos h, if_pos h, h]
    · simp [h]
  · by_cases h : q.dst a = i
    · rw [if_pos h, if_pos h, h]
    · simp [h]

theorem originalTime_bracket_as_products (s : Finset J) (i : I) :
    bracket q k s i = ∑ a ∈ s, originalTimeProduct (k:=k) q i a := by
  rw [originalTime_bracket_as_words]
  exact Finset.sum_congr rfl (fun a _ => originalTimeTerm_products q i a)

end General

variable {k J : Type} [Field k] {Q : GradedQuiver (Option Unit) J}
variable (E : CoefficientDifferential (k:=k) (gamma Q))

/-- The given time generator in the literal uncut PC model. -/
def originalPCTime (i : Option Unit) : Dual k (Test k (Option Unit) (Letter (Option Unit) J) (gamma Q)) :=
  (E.differential.pathChart (none : Option Unit)).single i [time i]

theorem originalPCTime_coeff (i : Option Unit) :
    chart.values (originalPCTime E i) = single (q:=Q) i [time i] := by
  change chart.values (chart.values.symm (single (q:=Q) i [time i])) = _
  exact LinearEquiv.apply_symm_apply _ _

theorem originalPCTime_coefficient_degree (i : Option Unit) :
    homogeneous (-2) (chart.values (originalPCTime E i)) := by
  rw [originalPCTime_coeff]
  exact atom_grade (k:=k) (q:=gamma Q) i [time i]

theorem originalPCTime_d_read [Fintype J] :
    (∀ i, (E.differential.pathChart (none : Option Unit)).values
      (((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCTime E i)) =
        ∑ a : J, originalTimeProduct (k:=k) Q i a) ↔
    (∀ i p, E.d (single (q:=Q) i [time i]) p = bracket Q k Finset.univ i p) := by
  have hf (i : Option Unit) : (E.differential.pathChart (none : Option Unit)).values
      (((E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCTime E i)) =
        E.d (single (q:=Q) i [time i]) := by
    rw [E.read_d, originalPCTime_coeff]
  constructor
  · intro h i p
    have eq := h i
    rw [hf i, ← originalTime_bracket_as_products Q Finset.univ i] at eq
    exact congrFun eq p
  · intro h i
    rw [hf i, ← originalTime_bracket_as_products Q Finset.univ i]
    exact funext (h i)

#print axioms originalTime_bracket_as_products
#print axioms originalPCTime_coefficient_degree
#print axioms originalPCTime_d_read
end HigherReconstruction.PCDual.GZ.Literal
end
