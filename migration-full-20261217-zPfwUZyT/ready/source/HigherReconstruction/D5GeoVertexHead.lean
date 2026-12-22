import HigherReconstruction.D5GeoPathSplit

/-! # Extracting the two lowest path coefficients on the formal disk -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

open Edge

def coef₀ (v : V) (w : List Edge) (p : P K) : K :=
  PowerSeries.constantCoeff (coeff (R:=Base K) v w p)

def point (p : P K) (v : V) : K := coef₀ v [] p

def liftPoints (f : V → K) : P K := ∑ i, PowerSeries.C (f i) • e i

theorem coeff_points (v : V) (w : List Edge) (f : V → K) :
    coeff (R:=Base K) v w (liftPoints f) = if w=[] then PowerSeries.C (f v) else 0 := by
  simp [liftPoints,coeff_e,mul_ite,ite_and]

theorem left_points (p : P K) (v : V) (w : List Edge) (f : V → K) :
    coeff (R:=Base K) v w (liftPoints f * p) =
      PowerSeries.C (f v) * coeff (R:=Base K) v w p := by
  rw [coeff_mul,sumCuts_only_first]
  · rw [coeff_points,if_pos rfl];rfl
  · intro l _ hl; rw [coeff_points,if_neg hl,zero_mul]

theorem right_points (p : P K) (v : V) (w : List Edge) (f : V → K) :
    coeff (R:=Base K) v w (p * liftPoints f) =
      PowerSeries.C (f (finish D v w)) * coeff (R:=Base K) v w p := by
  rw [coeff_mul,sumCuts_only_last]
  · rw [coeff_points,if_pos rfl,mul_comm]
  · intro _ r hr; rw [coeff_points,if_neg hr,mul_zero]

theorem remove_head (p : P K) : p - liftPoints (point p) ∈ F K 1 := by
  rw [F_iff]
  intro v w j h
  have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
  have hj : j = 0 := by omega
  rw [hw,hj,map_sub,coeff_points,if_pos rfl,map_sub,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_C,point,coef₀,sub_self]

theorem src_distinct (a : Edge) : src (rev a) ≠ src a := by cases a <;> decide

theorem endpoints (a b : Edge) : src a = src b → src (rev a) = src (rev b) → a=b := by
  cases a <;> cases b <;> decide

def rawBlock (a : Edge) (p : P K) := e (src (rev a)) * p * e (src a)

theorem raw_coeff (a : Edge) (p : P K) (v : V) (w : List Edge) :
    coeff (R:=Base K) v w (rawBlock a p) =
      if v=src (rev a) ∧ finish D v w=src a then coeff (R:=Base K) v w p else 0 := by
  rw [rawBlock,right,left]
  split <;> rename_i h <;> simp [h]

theorem raw_nil (a : Edge) (p : P K) (v : V) :
    coeff (R:=Base K) v [] (rawBlock a p) = 0 := by
  rw [raw_coeff,if_neg]
  exact fun h => src_distinct a (h.1.symm.trans h.2)

theorem raw_single (a d : Edge) (p : P K) (v : V) :
    coeff (R:=Base K) v [d] (rawBlock a p) =
      if v=src (rev a) ∧ d=rev a then coeff (R:=Base K) v [d] p else 0 := by
  rw [raw_coeff]
  by_cases hv : v=src (rev a)
  · by_cases he : d=rev a
    · subst d; rw [if_pos ⟨hv,by change src (rev (rev a))=src a;rw [rev_rev]⟩,if_pos ⟨hv,rfl⟩]
    · rw [if_neg (show ¬(v=src (rev a) ∧ d=rev a) from fun h => he h.2)]
      split
      · next hf =>
        apply coeff_zero
        intro h
        have h' : src (rev d)=src a := hf.2
        exact he (endpoints _ _ (h.1.trans hv) (by rw [rev_rev]; exact h'))
      · rfl
  · simp [hv]

def initial (a : Edge) (p : P K) : K := coef₀ (src (rev a)) [rev a] p

theorem block_initial (a : Edge) (p : P K) :
    rawBlock a p - PowerSeries.C (initial a p) • arrow (rev a) ∈ F K 2 := by
  rw [F_iff]
  intro v w j h
  rw [map_sub,map_smul,smul_eq_mul,coeff_arrow]
  cases w with
  | nil => simp [raw_nil]
  | cons d w =>
    have hj : j=0 := by simp only [List.length_cons] at h;omega
    have hw : w=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h;omega)
    subst w
    rw [raw_single,hj,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    by_cases he : v=src (rev a) ∧ d=rev a
    · obtain ⟨rfl,rfl⟩ := he; simp [initial,coef₀]
    · simp [he]


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
