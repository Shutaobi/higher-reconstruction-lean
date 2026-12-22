import HigherReconstruction.OddRoofGridExtend
import HigherReconstruction.OddRoofFlowRead
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ}
namespace Series
omit [CharZero k] in
theorem slot_continuous (T : Series P W) {u v : Word k I} {r s t p : ℤ}
    {x y : LP k I} (hu : Bound W r u) (hv : Bound W t v)
    (hx : x ∈ Weight.Pos k I W p) (hy : y ∈ Weight.Pos k I W p)
    (he : 1 ≤ s) (hxy : x - y ∈ Weight.space k I W p s) :
    T.U (u ++ (p,x)::v) - T.U (u ++ (p,y)::v) ∈
      tail P .even (W:ℤ) (r+s+t) (out (u ++ (p,x)::v)) := by
  obtain ⟨F,hF⟩ := T.slot u v p
  have hz : x-y ∈ Weight.Pos k I W p := Submodule.sub_mem _ hx hy
  have hw : Bound W (r+s+t) (u ++ (p,x-y)::v) := by
    simpa [List.append_assoc] using (hu.snoc he hxy).concat hv
  have H := T.estimate hw
  rw [Grid.replace u v p (x-y) x] at H
  rw [← hF x hx, ← hF y hy, ← map_sub, hF (x-y) hz]
  exact H
omit [CharZero k] [Fintype I] in
theorem length_le_depth {r : ℤ} {u : Word k I} (h : Bound W r u) : (u.length : ℤ) ≤ r := by
  induction h with
  | empty => simp
  | snoc _ hs _ ih => simp only [List.length_append, List.length_singleton,Nat.cast_add,Nat.cast_one]; omega

omit [CharZero k] in
theorem arity_coefficient_zero (T : Series P W) {r : ℤ} {u : Word k I}
    (hu : Bound W r u) (w : List (E P)) (j : E P)
    (hw : weight P (W:ℤ) false w j < (u.length : ℤ)) :
    T.U u w j = 0 :=
  coefficient_zero (T.estimate hu) w j (lt_of_lt_of_le hw (length_le_depth hu))

theorem slot_word_congr (T : Series P W) {u v : Word k I} {r s t p : ℤ}
    {x y : LP k I} (hu : Bound W r u) (hv : Bound W t v)
    (hx : x ∈ Weight.Pos k I W p) (hy : y ∈ Weight.Pos k I W p)
    (he : 1 ≤ s) (hxy : x - y ∈ Weight.space k I W p s)
    (w : List (E P)) {m : ℕ}
    (hm : cutoff I (W:ℤ) (out (u ++ (p,x)::v)) w.length ≤ m)
    (hh : (m:ℤ)+1 ≤ r+s+t) :
    T.U (u ++ (p,x)::v) w = T.U (u ++ (p,y)::v) w := by
  have H := T.slot_continuous hu hv hx hy he hxy
  have e := word_vanish P (tail_mono P hh H) w hm
  exact sub_eq_zero.mp (by simpa only [Pi.sub_apply] using e)

#print axioms slot_word_congr
#print axioms slot_continuous
#print axioms length_le_depth
#print axioms arity_coefficient_zero
end Series
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
