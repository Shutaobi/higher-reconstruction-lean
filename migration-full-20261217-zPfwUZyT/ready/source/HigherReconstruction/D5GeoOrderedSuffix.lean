import HigherReconstruction.D5GeoOrderedPieces

/-! # Last-arrow expansion with arbitrary scalar coefficient series -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered


theorem read_suffix (p : P K) (v : V) (w : List Edge) (j : Edge) :
    coeff (R:=Base K) v w (rstrip j p) = coeff (R:=Base K) v (w++[j]) p := rfl

theorem rstrip_add (j : Edge) (p q : P K) :
    rstrip j (p+q) = rstrip j p + rstrip j q := by
  apply ext
  intro v w
  simp only [map_add,read_suffix]

theorem rstrip_smul (j : Edge) (f : Base K) (p : P K) :
    rstrip j (f • p) = f • rstrip j p := by
  apply ext
  intro v w
  simp only [map_smul,read_suffix]

theorem rstrip_vertex (j : Edge) (i : V) (p : P K) :
    rstrip j (p*e i) = if src (rev j)=i then rstrip j p else 0 := by
  apply ext
  intro v w
  rw [read_suffix,right,show finish D v (w++[j]) = src (rev j) by rw [finish_append];rfl]
  split <;> simp [read_suffix]

theorem rstrip_arrow (i j : Edge) (p : P K) :
    rstrip j (p*arrow i) = if j=i then p*e (src i) else 0 := by
  apply ext
  intro v w
  rw [read_suffix,append]
  by_cases h : j=i <;> simp [h,right]

theorem rstrip_bundle (j : Edge) (f : V → Base K) : rstrip j (bundle f) = 0 := by
  apply ext
  intro v w
  simp [read_suffix,coeff_bundle]

theorem rstrip_high (j : Edge) {p : P K} {n : ℕ} (h : p ∈ F K (n+1)) :
    rstrip j p ∈ F K n := by
  rw [F_iff]
  intro v w m hm
  rw [read_suffix]
  exact (F_iff _ _).mp h v _ _ (by simp;omega)

theorem smaller_high {p : P K} {n : ℕ} (h : p ∈ F K (n+1)) :
    smaller p ∈ F K n := by
  rw [F_iff]
  intro v w m hm
  rw [smaller,coeff_bundle]
  split
  · rw [shiftDown,PowerSeries.coeff_mk]
    exact (F_iff _ _).mp h v [] _ (by simp;omega)
  · exact map_zero _

theorem suffix_split (p : P K) :
    p = scalarPart p + ∑ j : Edge, rstrip j p * arrow j := by
  apply ext
  intro v w
  rw [map_add,map_sum,scalarPart,coeff_bundle]
  induction w using List.reverseRecOn with
  | nil => simp [coeff_mul,sumCuts,coeff_arrow]
  | append_singleton w j _ =>
    rw [if_neg (by simp),zero_add,Finset.sum_eq_single j]
    · exact (right_nonempty _ _ _ _).symm
    · intro i _ h; rw [append,if_neg fun e => h e.2.symm]
    · simp

theorem order_split (p : P K) :
    p = head p + τ K * smaller p + ∑ j : Edge, rstrip j p * arrow j := by
  rw [← scalar_split]
  exact suffix_split p


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
