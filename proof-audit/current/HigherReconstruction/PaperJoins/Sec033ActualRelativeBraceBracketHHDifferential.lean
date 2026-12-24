import HigherReconstruction.PaperJoins.Sec033ActualRelativeTaggedWordCutLinearity
import HigherReconstruction.PaperJoins.Sec033ActualCliffordProductAndFramePeriodTranslation
import HigherReconstruction.OddRoofDG

/-! Remark3.3 actual single brace, bracket and Hochschild differential on
period-balanced words. No new Hochschild operation is defined: cuts_map
tracks original cuts under tagged independent central translations. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
variable {k T : Type*} [Field k]
set_option maxHeartbeats 1100000

private theorem tagged_degree33 (d : Bool) (g : T → ℤ) (s : ℤ) (w : List (PeriodTag33 T)) :
    degree (wt d g) (w.map (periodApplyTag33 s)) =
      degree (wt d g) (w.map Prod.fst) + step d*s*periodTagTotal33 w := by
  induction w with
  | nil => simp [degree,periodTagTotal33]
  | cons a w ih =>
    change wt d g (periodApplyTag33 s a) + degree (wt d g) (w.map (periodApplyTag33 s)) =
      wt d g a.1 + degree (wt d g) (w.map Prod.fst) + step d*s*periodTagTotal33 (a::w)
    rw [ih,periodTags_total_cons33]
    simp only [wt,periodApplyTag33]
    ring

/-- The original one-brace is closed on the actual relative cochains,
including nullary insertions. Even translation degree is the exact
hypothesis (s=1 even and s=2 odd). -/
theorem periodBalanced_brace_one33 (d : Bool) (g : T → ℤ) (s q : ℤ)
    (hs : step d*s=2) {f h : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (hh : PeriodBalanced33 s h) :
    PeriodBalanced33 s (brace (wt d g) f [(q,h)]) := by
  apply periodBalanced_of_tagged33
  intro w
  simp only [brace,aux,zero_add]
  rw [cuts_map,cuts_map,map_list_sum,List.map_map,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ hc
  have ht : periodTagTotal33 l + periodTagTotal33 m + periodTagTotal33 r =
      periodTagTotal33 w := by
    rw [← cuts_eq hc,periodTags_total_append33,periodTags_total_append33]
    ring
  have hsign : koszulSign k (q*degree (wt d g) (l.map (periodApplyTag33 s))) =
      koszulSign k (q*degree (wt d g) (l.map Prod.fst)) := by
    rw [tagged_degree33,hs,mul_add,show q*(2*periodTagTotal33 l)=2*(q*periodTagTotal33 l) by ring,sign_even]
  simp only [Function.comp_apply]
  rw [hsign,periodBalanced_tagged33 hh m,periodBalanced_cut_linear33 hf l r (periodTagTotal33 m),
    ht,map_smul]

theorem periodBalanced_bracket33 (d : Bool) (g : T → ℤ) (s p q : ℤ)
    (hs : step d*s=2) {f h : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (hh : PeriodBalanced33 s h) :
    PeriodBalanced33 s (bracket (wt d g) p q f h) := by
  rw [bracket]
  exact (periodBalancedSpace33 (k:=k) (T:=T) s).sub_mem
    (periodBalanced_brace_one33 d g s q hs hf hh)
    (periodBalanced_smul33 (periodBalanced_brace_one33 d g s p hs hh hf) _)

variable {I : Type*} [CharZero k] [Fintype I] [DecidableEq I] (P : Palette k I)

private theorem mu_even_period_formula33 (a b : P.S × ℤ) :
    mu₀ P [a,b] = koszulSign k (wt false P.g a) •
      Characteristic.Unfold.shift (a.2+b.2) (P.basic.repr (a.1.val*b.1.val)) := by
  rw [mu₀,P.shift_basic,P.basic_eq,P.basic_eq]
  change _ • P.basic.repr ((period k a.2 • a.1.val)*(period k b.2 • b.1.val)) = _
  rw [smul_mul_assoc,mul_smul_comm,← mul_smul,periods]

theorem periodBalanced_muEven33 : PeriodBalanced33 1 (mu₀ P) := by
  apply periodBalanced_of_tagged33
  intro w
  match w with
  | [] | [_] | _::_::_::_ => simp [mu₀]
  | [⟨a,m⟩,⟨b,n⟩] =>
    simp only [List.map_cons,List.map_nil,periodApplyTag33,one_mul,
      periodTagTotal33,mu_even_period_formula33]
    have h : wt false P.g (a.1,a.2+m) = wt false P.g a + 2*m := by
      simp only [wt,step]; ring
    rw [h,sign_even,map_smul,shift_join]
    have e : a.2+m+(b.2+n) = a.2+b.2+(m+n) := by ring
    rw [e]
    simp only [List.sum_cons,List.sum_nil,add_zero]

private theorem mu_odd_atom33 (a b : Prism.E P) :
    mu₁ P [a,b] = koszulSign k (wt true P.g a) • (dg₁ P).mul (Prism.atom P a) (Prism.atom P b) := by
  rw [mu₁]
  change _ = _ • coordMul P.odd (Finsupp.single a 1) (Finsupp.single b 1)
  rw [coordMul_basis]

theorem periodBalanced_muOdd33 : PeriodBalanced33 2 (mu₁ P) := by
  apply periodBalanced_of_tagged33
  intro w
  match w with
  | [] | [_] | _::_::_::_ => simp [mu₁]
  | [⟨a,m⟩,⟨b,n⟩] =>
    simp only [List.map_cons,List.map_nil,periodApplyTag33,
      periodTagTotal33,mu_odd_atom33]
    have h : wt true P.g (a.1,a.2+2*m) = wt true P.g a + 2*m := by
      simp only [wt,step,one_mul]; ring
    rw [h,sign_even,← Prism.actual_period_shift_atom33 P b (2*n),
      Prism.actual_odd_mul_period_right33,← Prism.actual_period_shift_atom33 P a (2*m),
      Prism.actual_odd_mul_period_left33,shift_join,map_smul]
    have e : 2*m+2*n=2*(m+n) := by ring
    rw [e]
    simp only [List.sum_cons,List.sum_nil,add_zero]

theorem periodBalanced_evenD33 {p : ℤ} {f : Co k (P.S × ℤ)}
    (hf : PeriodBalanced33 1 f) : PeriodBalanced33 1 (δ (dg₀ P) p f) := by
  rw [δ_eval,dg₀_m,differential]
  exact periodBalanced_bracket33 false P.g 1 1 p (by decide) (periodBalanced_muEven33 P) hf

theorem periodBalanced_oddD33 {p : ℤ} {f : Co k (P.S × ℤ)}
    (hf : PeriodBalanced33 2 f) : PeriodBalanced33 2 (δ (dg₁ P) p f) := by
  rw [δ_eval,dg₁_m,differential]
  exact periodBalanced_bracket33 true P.g 2 1 p (by decide) (periodBalanced_muOdd33 P) hf

#print axioms periodBalanced_brace_one33
#print axioms periodBalanced_bracket33
#print axioms periodBalanced_evenD33
#print axioms periodBalanced_oddD33
end HigherReconstruction.OddRoof.Taylor
