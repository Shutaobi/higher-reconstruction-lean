import HigherReconstruction.PaperJoins.Sec033ActualPeriodBalancedArrayReynoldsRestriction

/-! Remark3.3: independently translating central powers in several slots
of the same actual Taylor word. Tag the original slots with integer shifts,
so existing cuts_map can later track all of them without changing order. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
variable {k T : Type*} [Field k]
set_option maxHeartbeats 850000

abbrev PeriodTag33 (T : Type*) := (T × ℤ) × ℤ

def periodApplyTag33 (s : ℤ) (a : PeriodTag33 T) : T × ℤ :=
  (a.1.1,a.1.2+s*a.2)

def periodTagTotal33 (w : List (PeriodTag33 T)) : ℤ := (w.map Prod.snd).sum

def zeroPeriodTags33 (w : List (T × ℤ)) : List (PeriodTag33 T) :=
  w.map fun a => (a,0)

@[simp] theorem periodTags_total_append33 (l r : List (PeriodTag33 T)) :
    periodTagTotal33 (l++r) = periodTagTotal33 l + periodTagTotal33 r := by
  simp [periodTagTotal33]

@[simp] theorem periodTags_total_cons33 (a : PeriodTag33 T) (w : List (PeriodTag33 T)) :
    periodTagTotal33 (a::w) = a.2 + periodTagTotal33 w := rfl

theorem periodTags_apply_zero33 (s : ℤ) (w : List (T × ℤ)) :
    (zeroPeriodTags33 w).map (periodApplyTag33 s) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (a.1,a.2+s*0)::(zeroPeriodTags33 w).map (periodApplyTag33 s) = a::w
    rw [ih,mul_zero,add_zero]

theorem periodTags_forget_zero33 (w : List (T × ℤ)) :
    (zeroPeriodTags33 w).map Prod.fst = w := by
  simp [zeroPeriodTags33,Function.comp_def]

theorem periodTags_total_zero33 (w : List (T × ℤ)) :
    periodTagTotal33 (zeroPeriodTags33 w) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change 0 + periodTagTotal33 (zeroPeriodTags33 w) = 0
    rw [ih,zero_add]

/-- Full integer period balancing in any number of original slots under
an arbitrary untouched prefix. -/
theorem periodBalanced_taggedPrefix33 {s : ℤ} {f : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (v : List (T × ℤ)) (w : List (PeriodTag33 T)) :
    f (v ++ w.map (periodApplyTag33 s)) =
      Characteristic.Unfold.shift (s*periodTagTotal33 w) (f (v ++ w.map Prod.fst)) := by
  induction w generalizing v with
  | nil =>
    simp [periodTagTotal33]
  | cons a w ih =>
    rcases a with ⟨⟨b,e⟩,n⟩
    simp only [List.map_cons,periodApplyTag33,periodTags_total_cons33]
    rw [periodBalanced_slot33 hf v (w.map (periodApplyTag33 s)) b e n]
    have h := ih (v++[(b,e)])
    simp only [List.append_assoc,List.singleton_append] at h
    rw [h,shift_join]
    have e : s*periodTagTotal33 w + s*n = s*(n+periodTagTotal33 w) := by ring
    rw [e]

theorem periodBalanced_tagged33 {s : ℤ} {f : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (w : List (PeriodTag33 T)) :
    f (w.map (periodApplyTag33 s)) =
      Characteristic.Unfold.shift (s*periodTagTotal33 w) (f (w.map Prod.fst)) := by
  simpa only [List.nil_append] using periodBalanced_taggedPrefix33 hf [] w

theorem periodBalanced_of_tagged33 {s : ℤ} {f : Co k (T × ℤ)}
    (h : ∀ w : List (PeriodTag33 T), f (w.map (periodApplyTag33 s)) =
      Characteristic.Unfold.shift (s*periodTagTotal33 w) (f (w.map Prod.fst))) :
    PeriodBalanced33 s f := by
  apply periodBalanced_of_slot33
  intro l r b e n
  simpa only [List.map_append,List.map_cons,periodApplyTag33,Prod.fst,Prod.snd,
    periodTags_apply_zero33,periodTags_forget_zero33,periodTags_total_append33,
    periodTags_total_cons33,periodTags_total_zero33,zero_add,add_zero] using
    h (zeroPeriodTags33 l ++ ((b,e),n)::zeroPeriodTags33 r)

/-- The actual finite basis coefficient linear combination of a relative
outer cochain respects relative balancing through a translated inner
letter and all untouched slots at once. -/
theorem periodBalanced_cut_linear33 {s : ℤ} {f : Co k (T × ℤ)}
    (hf : PeriodBalanced33 s f) (l r : List (PeriodTag33 T)) (m : ℤ)
    (z : Letters k (T × ℤ)) :
    Finsupp.linearCombination k
      (fun a => f (l.map (periodApplyTag33 s) ++ a::r.map (periodApplyTag33 s)))
      (Characteristic.Unfold.shift (s*m) z) =
    Characteristic.Unfold.shift (s*(periodTagTotal33 l + m + periodTagTotal33 r))
      (Finsupp.linearCombination k (fun a => f (l.map Prod.fst ++ a::r.map Prod.fst)) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a c =>
    rw [Characteristic.Unfold.shift_single,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,map_smul]
    apply congrArg (c • ·)
    simpa only [List.map_append,List.map_cons,periodApplyTag33,periodTags_total_append33,
      periodTags_total_cons33,Prod.fst,Prod.snd,add_assoc] using
      periodBalanced_tagged33 hf (l ++ (a,m)::r)

#print axioms periodBalanced_tagged33
#print axioms periodBalanced_cut_linear33
end HigherReconstruction.OddRoof.Taylor
