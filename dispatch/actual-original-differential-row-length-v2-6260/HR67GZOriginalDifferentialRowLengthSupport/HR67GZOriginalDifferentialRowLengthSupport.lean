import HigherReconstruction.HR67GZOriginalMonomialDifferentialFloor
import HigherReconstruction.GZSandwichDegreeImage

/-! The actual continuous differential row uses only strictly shorter
input words. This is the weight of the original letters, not the
number of formal contracting h's in the bar construction. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} [Fintype J]

theorem originalNativeDifferentialRow_support_length
    (E : CoefficientDifferential (k:=k) (gamma q)) (W : Series k J)
    (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
    (p z : (gamma q).Path) (hz : z ∈ (differentialRows E p).support) :
    z.arrows.length < p.arrows.length := by
  by_contra h
  have hzero : E.d (Pi.single z (1 : k)) p = 0 :=
    originalMarkedGamma_path_column_d_floor (asGamma E W normal rev timeRows) z p (by omega)
  have hn := Finsupp.mem_support_iff.mp hz
  change toTest E.d E.continuous (test k I (Letter I J) (gamma q) p) z ≠ 0 at hn
  exact hn ((toTest_apply_test E.d E.continuous p z).trans hzero)

/-- The same native row-finite map advances every actual word-length
cut. No finite support of the output of a reverse letter is assumed. -/
theorem originalNativeDifferential_raises_length
    (E : CoefficientDifferential (k:=k) (gamma q)) (W : Series k J)
    (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) :
    Raises (fun p : (gamma q).Path => p.arrows.length) E.d := by
  intro n x y h p hp
  rw [← differential_apply E x, ← differential_apply E y]
  change RowFinite.pair x (differentialRows E p) = RowFinite.pair y (differentialRows E p)
  simp only [RowFinite.pair, Finsupp.lsum_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro z hz
  have hzp := originalNativeDifferentialRow_support_length E W normal rev timeRows p z hz
  change p.arrows.length < n + 1 at hp
  have hzcut : z.arrows.length < n := lt_of_lt_of_le hzp (Nat.le_of_lt_succ hp)
  rw [h z hzcut]

#print axioms originalNativeDifferentialRow_support_length
#print axioms originalNativeDifferential_raises_length
end HigherReconstruction.PCDual.GZ.Literal
end
