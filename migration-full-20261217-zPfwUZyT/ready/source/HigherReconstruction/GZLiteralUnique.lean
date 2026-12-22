import HigherReconstruction.GZLiteralAtoms
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (D E : CoefficientDifferential (k:=k) q)

theorem generator_zero (i : I) (s : List J) (h : wordDegree q s = 0) :
    D.d (atom i s) = 0 := by
  have g := atom_grade (k:=k) (q:=q) i s
  rw [h] at g
  have o := D.grade _ _ g
  funext p
  apply o
  unfold degree
  omega

theorem words_equal
    (v : ∀ i, D.d (atom i []) = E.d (atom i []))
    (a : ∀ b : J, D.d (atom (q.src b) [b]) = E.d (atom (q.src b) [b]))
    (i : I) (s : List J) (hs : q.Composable i s) : D.d (atom i s) = E.d (atom i s) := by
  induction s generalizing i with
  | nil => exact v _
  | cons b t ih =>
    rw [← atom_cons _ _ _ hs,D.leibniz,E.leibniz]
    rw [← hs.1,a b,ih (q.dst b) hs.2]

theorem unique_diff
    (v : ∀ i, D.d (atom i []) = E.d (atom i []))
    (a : ∀ b : J, D.d (atom (q.src b) [b]) = E.d (atom (q.src b) [b])) : D.d = E.d := by
  have eq : toTest D.d D.continuous = toTest E.d E.continuous := by
    apply Finsupp.lhom_ext
    intro p c
    have h : Finsupp.single p c = c • test k I J q p := by simp [test,Finsupp.smul_single]
    rw [h,map_smul,map_smul]
    congr 1
    ext z
    rw [toTest_apply_test,toTest_apply_test,← atom_path z]
    exact congrFun (words_equal D E v a z.start z.arrows z.valid) p
  ext x p
  let t := chart.values.symm x
  have H : du D.d t = du E.d t := by rw [du_eq D.d D.continuous,du_eq E.d E.continuous,eq]
  have H' := congrArg (fun y => chart.values y p) H
  change chart.values (chart.values.symm (D.d (chart.values (chart.values.symm x)))) p =
    chart.values (chart.values.symm (E.d (chart.values (chart.values.symm x)))) p at H'
  simpa only [LinearEquiv.apply_symm_apply] using H'

theorem gamma_unique [Fintype J] (W : Moser.Series k J)
    (D E : CoefficientDifferential (k:=k) (gamma q))
    (d_rev : ∀ a p, D.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (e_rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (d_loop : ∀ i p, D.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
    (e_loop : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) :
    D.d = E.d := by
  have same (i : I) (w : List (Letter I J)) : atom (k:=k) (q:=gamma q) i w = single i w := by
    funext p
    by_cases h : p.start=i ∧ p.arrows=w <;> simp [atom,single,h]
  apply unique_diff D E
  · intro i
    exact (generator_zero D i [] rfl).trans (generator_zero E i [] rfl).symm
  · rintro ((a|a)|i)
    · exact (generator_zero D (q.src a) [original a] rfl).trans
        (generator_zero E (q.src a) [original a] rfl).symm
    · change D.d (atom (q.dst a) [reverse a]) = E.d (atom (q.dst a) [reverse a])
      rw [same]
      exact funext fun p => (d_rev a p).trans (e_rev a p).symm
    · change D.d (atom i [time i]) = E.d (atom i [time i])
      rw [same]
      exact funext fun p => (d_loop i p).trans (e_loop i p).symm

#print axioms unique_diff
#print axioms gamma_unique
end HigherReconstruction.PCDual.GZ.Literal

