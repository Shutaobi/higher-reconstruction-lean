import HigherReconstruction.HHBarCFPolar
import HigherReconstruction.BarNormalizedDefect
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
open scoped Classical
namespace CF
variable {k A Z : Type*} [Field k] [Fintype A]
    {g : A → ℤ} {m : List A → Letters k A}
    {p : List A → A → MvPolynomial Z k}
/-! Reconstitute the full suspended coderivation square from the
one-output Taylor equations. No positively graded assumption. -/
theorem project_letter (m : List A → Letters k A) (l r : List A) (x : Letters k A) (c : A) :
    taylor m (word l * letter x * word r) c =
      ∑ a : A, x a * m (l ++ [a] ++ r) c := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,mul_add,add_mul,map_add,Finsupp.add_apply,hx,hy]
    simp only [Finsupp.add_apply,add_mul,Finset.sum_add_distrib]
  | single b t =>
    rw [letter_single,mul_smul_comm,smul_mul_assoc,← BarTriangular.word_append,
      ← BarTriangular.word_append,map_smul,Finsupp.smul_apply,smul_eq_mul,taylor_word]
    simp only [Finsupp.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    cases l <;> rfl

theorem project_site (g : A → ℤ) (m : List A → Letters k A) (s : ThreePieces A) (c : A) :
    taylor m (insertAt g m s) c = koszulSign k (degree g s.1) *
      ∑ a : A, m s.2.1 a * m (s.1 ++ [a] ++ s.2.2) c := by
  rw [insertAt,map_smul,Finsupp.smul_apply,smul_eq_mul,project_letter]

theorem square (e : Polarized g p) (x : Z → k)
    (v : ∀ w a, MvPolynomial.aeval x (p w a) = m w a) (hm : Parity g g 1 m) :
    (insertionBar g m).comp (insertionBar g m) = 0 := by
  apply (Smith.square_relative hm).detect rfl rfl
  rw [← LinearMap.comp_assoc,HigherReconstruction.BarNormalizedDefect.corestrict_insertion]
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,insertionBar_word,map_list_sum,List.map_map,LinearMap.zero_apply,
    ← List.sum_toFinset _ (insertionSites_nodup _)]
  ext c
  rw [Finsupp.finset_sum_apply,Finsupp.zero_apply]
  simp only [Function.comp_def,project_site]
  exact evaluated e x v w c

#print axioms project_site
#print axioms square
end CF
end HigherReconstruction.Characteristic.Unfold
