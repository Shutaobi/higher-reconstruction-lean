import HigherReconstruction.PaperJoins.Sec033ActualEvenRelativeProjectionOnAllFilteredTails
import HigherReconstruction.PaperJoins.Sec033ActualRelativeBraceBracketHHDifferential

/-! Remark3.3 even projection is a genuine chain retraction. On a pure
exterior word every multiplication of its letters stays at Laurent power
zero, including the original signed product. The two actual braces in δ
therefore agree before and after the projection on these ground words. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
variable {k T : Type*} [Field k]
set_option maxHeartbeats 1100000

theorem periodBalanced_eq_of_ground33 {f h : Co k (T × ℤ)}
    (hf : PeriodBalanced33 1 f) (hh : PeriodBalanced33 1 h)
    (e : ∀ w : List T, f (plain w) = h (plain w)) : f = h := by
  rw [← evenRelativeProjection_id33 hf,← evenRelativeProjection_id33 hh]
  funext w
  rw [evenRelativeProjection_eval33,evenRelativeProjection_eval33,periodGround33,e]

variable {I : Type*} [CharZero k] [Fintype I] [DecidableEq I] (P : Palette k I)

/-- The genuine physical suspended product on the pure exterior word has
no Laurent exponent even in its internal coefficient after multiplication. -/
private theorem muEven_ground_support33 (w : List P.S) {a : P.S × ℤ}
    (ha : a ∈ (mu₀ P (plain w)).support) : a.2 = 0 := by
  match w with
  | [] | [_] | _::_::_::_ => simp [plain,mu₀] at ha
  | [x,y] =>
    have hm : mu₀ P [(x,0),(y,0)] =
        koszulSign k (wt false P.g (x,0)) • P.basic.repr (x.val*y.val) := by
      rw [mu₀,P.basic_eq,P.basic_eq]
      change _ • P.basic.repr ((period k 0 • x.val)*(period k 0 • y.val)) = _
      rw [show period k 0=1 from rfl,one_smul,one_smul]
    change a ∈ (mu₀ P [(x,0),(y,0)]).support at ha
    rw [hm] at ha
    have he : a∈(P.basic.repr (x.val*y.val)).support := by
      rw [Finsupp.mem_support_iff] at ha ⊢
      intro h
      apply ha
      rw [Finsupp.smul_apply,h,smul_zero]
    exact P.product_zero x y a he

private theorem even_proj_brace_inner_ground33 (p : ℤ) (f : Co k (P.S × ℤ)) (w : List P.S) :
    brace (wt false P.g) (mu₀ P) [(p,evenRelativeProjection33 f)] (plain w) =
      brace (wt false P.g) (mu₀ P) [(p,f)] (plain w) := by
  simp only [plain,brace,aux,zero_add]
  rw [cuts_map,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ _
  simp only [Function.comp_apply]
  change _ • Finsupp.linearCombination k _ (evenRelativeProjection33 f (plain m)) =
      _ • Finsupp.linearCombination k _ (f (plain m))
  rw [evenRelativeProjection_plain33]

private theorem even_proj_brace_outer_ground33 (f : Co k (P.S × ℤ)) (w : List P.S) :
    brace (wt false P.g) (evenRelativeProjection33 f) [(1,mu₀ P)] (plain w) =
      brace (wt false P.g) f [(1,mu₀ P)] (plain w) := by
  simp only [plain,brace,aux,zero_add]
  rw [cuts_map,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ _
  simp only [Function.comp_apply]
  simp only [one_mul]
  apply congrArg (koszulSign k (degree (wt false P.g) (plain l)) • ·)
  rw [Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro a ha
  change a ∈ (mu₀ P (plain m)).support at ha
  have hz := muEven_ground_support33 P m ha
  have ea : a = (a.1,0) := Prod.ext rfl hz
  have ew : plain l ++ a::plain r = plain (l++a.1::r) := by
    simp only [plain,List.map_append,List.map_cons,← ea]
  change _ • evenRelativeProjection33 f (plain l ++ a::plain r) =
      _ • f (plain l ++ a::plain r)
  rw [ew,evenRelativeProjection_plain33]

/-- Exact chain retraction on original actual unrestricted cochains.
Combined with its already constructed normalization and tail preservation,
this supplies relative even cohomology without reusing an absolute gauge. -/
theorem evenRelativeProjection_chain33 (p : ℤ) (f : Co k (P.S × ℤ)) :
    evenRelativeProjection33 (δ (dg₀ P) p f) =
      δ (dg₀ P) p (evenRelativeProjection33 f) := by
  apply periodBalanced_eq_of_ground33 (evenRelativeProjection_balanced33 _)
    (periodBalanced_evenD33 P (evenRelativeProjection_balanced33 f))
  intro w
  rw [evenRelativeProjection_plain33]
  simp only [δ_eval,dg₀_m,differential,bracket,Pi.sub_apply,Pi.smul_apply]
  rw [even_proj_brace_inner_ground33 P p f w,even_proj_brace_outer_ground33 P f w]

#print axioms evenRelativeProjection_chain33
end HigherReconstruction.OddRoof.Taylor
