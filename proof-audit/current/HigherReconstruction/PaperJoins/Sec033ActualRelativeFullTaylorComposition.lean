import HigherReconstruction.PaperJoins.Sec033ActualRelativeTaggedWordCutLinearity
import HigherReconstruction.OddRoofGaugeUnit

/-! Remark3.3: true relative Taylor composition. The existing cut
expansion acts on all independently translated tensor slots; no
assumption of q-linearity or only unary period marking appears. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open scoped Classical
variable {k T : Type*} [Field k]
set_option maxHeartbeats 1150000
set_option maxRecDepth 3000

abbrev PeriodLetterTag33 (k T : Type*) [Field k] := Letters k (T×ℤ) × ℤ

def periodLetterTotal33 (w : List (PeriodLetterTag33 k T)) : ℤ :=
  (w.map Prod.snd).sum

def periodLetterProduct33 (s : ℤ) : List (PeriodLetterTag33 k T) → Words k (T×ℤ)
  | [] => 1
  | a::w => letter (shift (s*a.2) a.1) * periodLetterProduct33 s w

def periodBaseProduct33 : List (PeriodLetterTag33 k T) → Words k (T×ℤ)
  | [] => 1
  | a::w => letter a.1 * periodBaseProduct33 w

/-- Actual evaluation of a relative Taylor row on a finite product of
independently shifted arbitrary finitely-supported letters. The untouched
prefix is retained; multilinearity is proved on each real coordinate. -/
theorem relativeTaylorProductPrefix33 {s : ℤ} {f : Co k (T×ℤ)}
    (hf : PeriodBalanced33 s f) (v : List (PeriodTag33 T)) (w : List (PeriodLetterTag33 k T)) :
    taylor f (word (v.map (periodApplyTag33 s))*periodLetterProduct33 s w) =
      shift (s*(periodTagTotal33 v+periodLetterTotal33 w))
        (taylor f (word (v.map Prod.fst)*periodBaseProduct33 w)) := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp [periodLetterProduct33,periodBaseProduct33,periodLetterTotal33,periodTagTotal33,taylor_word]
    | cons a v =>
      simp only [periodLetterProduct33,periodBaseProduct33,mul_one,periodLetterTotal33,
        List.map_nil,List.sum_nil,add_zero,List.map_cons,taylor_word]
      exact periodBalanced_tagged33 hf (a::v)
  | cons a w ih =>
    rcases a with ⟨x,n⟩
    induction x using Finsupp.induction_linear with
    | zero => simp [periodLetterProduct33,periodBaseProduct33]
    | add x y hx hy =>
      simp only [periodLetterProduct33,periodBaseProduct33,periodLetterTotal33,List.map_cons,
        List.sum_cons,map_add,add_mul,mul_add] at hx hy ⊢
      rw [hx,hy]
    | single a c =>
      simp only [periodLetterProduct33,periodBaseProduct33,shift_single,letter_single,
        smul_mul_assoc,mul_smul_comm,map_smul]
      apply congrArg (c • ·)
      rw [←mul_assoc,←word_append,←mul_assoc,←word_append]
      have e := ih (v++[(a,n)])
      simp only [List.map_append,List.map_cons,List.map_nil,periodApplyTag33] at e
      have he : periodTagTotal33 (v++[(a,n)])=periodTagTotal33 v+n := by
        rw [periodTags_total_append33]
        simp [periodTagTotal33]
      rw [he,add_assoc] at e
      change taylor f (word (v.map (periodApplyTag33 s)++[(a.1,a.2+s*n)]) * periodLetterProduct33 s w) =
        shift (s*(periodTagTotal33 v+(n+periodLetterTotal33 w)))
          (taylor f (word (v.map Prod.fst++[a])*periodBaseProduct33 w))
      exact e

theorem relativeTaylorProduct33 {s : ℤ} {f : Co k (T×ℤ)}
    (hf : PeriodBalanced33 s f) (w : List (PeriodLetterTag33 k T)) :
    taylor f (periodLetterProduct33 s w) =
      shift (s*periodLetterTotal33 w) (taylor f (periodBaseProduct33 w)) := by
  simpa only [List.map_nil,word_nil,one_mul,periodTagTotal33,List.sum_nil,zero_add] using
    relativeTaylorProductPrefix33 hf [] w

private theorem actualTaggedCutProduct33 {s : ℤ} {f : Co k (T×ℤ)}
    (hf : PeriodBalanced33 s f) (p : List (List (PeriodTag33 T))) :
    ((p.map (fun w=>letter (f (w.map (periodApplyTag33 s))))).prod) =
      periodLetterProduct33 s (p.map (fun w=>(f (w.map Prod.fst),periodTagTotal33 w))) := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    simp only [List.map_cons,List.prod_cons,periodLetterProduct33]
    rw [periodBalanced_tagged33 hf,ih]

private theorem actualBaseCutProduct33 (f : Co k (T×ℤ))
    (p : List (List (PeriodTag33 T))) :
    ((p.map (fun w=>letter (f (w.map Prod.fst)))).prod) =
      periodBaseProduct33 (p.map (fun w=>(f (w.map Prod.fst),periodTagTotal33 w))) := by
  induction p with
  | nil => rfl
  | cons w p ih => simp only [List.map_cons,List.prod_cons,periodBaseProduct33,ih]

private theorem actualTagSumCut33 (f : Co k (T×ℤ)) (p : List (List (PeriodTag33 T))) :
    periodLetterTotal33 (p.map (fun w=>(f (w.map Prod.fst),periodTagTotal33 w))) =
      periodTagTotal33 p.flatten := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    simp only [periodLetterTotal33,List.map_cons,List.sum_cons,List.flatten_cons,
      periodTags_total_append33]
    rw [←ih]
    rfl

/-- The genuine read of the original product of Taylor coalgebra
expansions is relative. This includes all finite cuts in expand. -/
theorem relativeTaylorComposition33 {s : ℤ} {f g : Co k (T×ℤ)}
    (hf : PeriodBalanced33 s f) (hg : PeriodBalanced33 s g) :
    PeriodBalanced33 s (fun w=>taylor f (expand g (word w))) := by
  apply periodBalanced_of_tagged33
  intro w
  rw [expand_word,expand_word,Characteristic.Unfold.cuts_map,Characteristic.Unfold.cuts_map, map_list_sum,map_list_sum,map_list_sum]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hc := (cut_blocks hp).1
  rw [actualTaggedCutProduct33 hg,actualBaseCutProduct33]
  rw [relativeTaylorProduct33 hf,actualTagSumCut33,hc]

#print axioms relativeTaylorProductPrefix33
#print axioms relativeTaylorComposition33
end HigherReconstruction.OddRoof.Taylor
