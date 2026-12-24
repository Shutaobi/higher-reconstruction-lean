import HigherReconstruction.PaperJoins.Sec033ActualPeriodBalancedArrayReynoldsRestriction
import HigherReconstruction.OddRoofSparse

/-! Remark3.3: the actual sparse section in the verified odd/even roof
respects relative period balancing. It is not asserted to be a chain map. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
variable {k I T : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)
set_option maxHeartbeats 850000

private theorem half_period33 (b : T) (e n : ℤ) :
    half (b,e+2*n) = (b,e/2+n) := by
  apply Prod.ext
  · rfl
  · change (e+2*n)/2=e/2+n
    omega

private theorem round_eq_even33 (w : List (T × ℤ)) :
    w = round w ↔ ∀ a ∈ w, a.2%2=0 := by
  induction w with
  | nil => simp [round]
  | cons a w ih =>
    have ha : a = twice (half a) ↔ a.2%2=0 := by
      rcases a with ⟨b,e⟩
      simp only [twice,half,Prod.mk.injEq,true_and]
      omega
    change a::w = twice (half a)::round w ↔ _
    rw [List.cons.injEq,ha,ih]
    constructor
    · rintro ⟨h,hw⟩ z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact hw z hz
    · intro h
      exact ⟨h a List.mem_cons_self, fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

private theorem round_period_iff33 (l r : List (T × ℤ)) (b : T) (e n : ℤ) :
    (l ++ (b,e+2*n)::r) = round (l ++ (b,e+2*n)::r) ↔
      (l ++ (b,e)::r) = round (l ++ (b,e)::r) := by
  rw [round_eq_even33,round_eq_even33]
  constructor
  · intro h a ha
    rcases List.mem_append.mp ha with hl | hr
    · exact h a (List.mem_append_left _ hl)
    · rcases List.mem_cons.mp hr with rfl | hr
      · have z := h (b,e+2*n) (List.mem_append_right _ List.mem_cons_self)
        change (e+2*n)%2=0 at z
        change e%2=0
        omega
      · exact h a (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
  · intro h a ha
    rcases List.mem_append.mp ha with hl | hr
    · exact h a (List.mem_append_left _ hl)
    · rcases List.mem_cons.mp hr with rfl | hr
      · have z := h (b,e) (List.mem_append_right _ List.mem_cons_self)
        change e%2=0 at z
        change (e+2*n)%2=0
        omega
      · exact h a (List.mem_append_right _ (List.mem_cons_of_mem _ hr))

omit [CharZero k] in
private theorem push_twice_period33 (n : ℤ) (x : Letters k (T × ℤ)) :
    push twice zeroQ (Characteristic.Unfold.shift n x) =
      Characteristic.Unfold.shift (2*n) (push twice zeroQ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a c =>
    rw [Characteristic.Unfold.shift_single,push_single,push_single,
      Characteristic.Unfold.shift_single]
    simp only [zeroQ,sign_zero,mul_one,twice,mul_add]

omit [CharZero k] in
/-- Same checked sparse lift: all-even branches preserve their actual
halved coordinates, and the zero branch stays zero under central shifts. -/
theorem periodBalanced_sparse33 {f : Arrays P} (hf : PeriodBalanced33 1 f) :
    PeriodBalanced33 2 (sparse P f) := by
  apply periodBalanced_of_slot33
  intro l r b e n
  rw [sparse_eval,sparse_eval]
  by_cases he : (l ++ (b,e)::r) = round (l ++ (b,e)::r)
  · have he' := (round_period_iff33 l r b e n).mpr he
    rw [if_pos he',if_pos he]
    simp only [List.map_append,List.map_cons,half_period33]
    have h := periodBalanced_slot33 hf (l.map half) (r.map half) b (e/2) n
    simp only [one_mul] at h
    change push twice zeroQ (f (l.map half ++ (b,e/2+n)::r.map half)) = _
    rw [h,push_twice_period33]
    rfl
  · have he' := fun hr => he ((round_period_iff33 l r b e n).mp hr)
    rw [if_neg he',if_neg he,map_zero]

#print axioms periodBalanced_sparse33
end HigherReconstruction.OddRoof.Taylor.Prism
