import HigherReconstruction.HHAngularCFPairs
/-! Ordered unshuffles. The complement symmetry below uses the *actual*
bracket, including the shifted sign Q₂(x,y)=(-1)^(|x|-1)[x,y].
No exchange property of the ordered input table itself is needed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset

def block (j : Fin n → Key I) (s : Finset (Fin n)) :=
  ∑ i ∈ s,susp (j i)

def cross (j : Fin n → Key I) (s : Finset (Fin n)) :=
  ∑ i ∈ s, ∑ t ∈ sᶜ, if t < i then susp (j i) * susp (j t) else 0

theorem block_degree (j : Fin n → Key I) (s : Finset (Fin n)) :
    Grid.index (Grid.sublist j s) - 1 = block j s := by
  unfold block Grid.index Grid.sublist
  rw [add_sub_cancel_right,List.map_map,Probe.order_sum]
  rfl

theorem cross_reverse (j : Fin n → Key I) (s : Finset (Fin n)) :
    cross j s + cross j sᶜ = block j s * block j sᶜ := by
  unfold cross block
  rw [compl_compl,Finset.sum_comm (s:=sᶜ),← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro t ht
  have ne : t ≠ i := by rintro rfl; exact mem_compl.mp ht hi
  rcases lt_or_gt_of_ne ne with h|h
  · rw [if_pos h,if_neg (not_lt.mpr h.le),add_zero]
  · rw [if_pos h,if_neg (not_lt.mpr h.le),zero_add,mul_comm]

theorem cross_sign (j : Fin n → Key I) (s : Finset (Fin n)) :
    Weight.χ k (cross j s) * Weight.χ k (block j s * block j sᶜ) =
      Weight.χ k (cross j sᶜ) := by
  rw [← cross_reverse,Weight.sign_sum,← mul_assoc,Weight.sign_square,one_mul]

theorem shifted_skew (p q : ℤ) (x y : Arrays P) :
    Weight.χ k (p-1) • br P .even p q x y =
      Weight.χ k ((p-1)*(q-1)) • (Weight.χ k (q-1) • br P .even q p y x) := by
  rw [br,Taylor.skew,smul_neg,smul_smul,smul_smul,← neg_smul]
  have e : -(Weight.χ k (p-1) * Weight.χ k (p*q)) =
      Weight.χ k ((p-1)*(q-1)) * Weight.χ k (q-1) := by
    rw [← Weight.sign_sum,← Weight.sign_step,← Weight.sign_sum]
    apply Weight.sign_congr
    rw [show p-1+p*q+1 = (p-1)*(q-1)+(q-1)+2*p by ring]
    omega
  change -(Weight.χ k (p-1) * Weight.χ k (p*q)) • _ = _
  rw [e]

def ordered (R : Grid.Table P) (j : Fin n → Key I) (s : Finset (Fin n)) : Arrays P :=
  Weight.χ k (cross j s) • Grid.outside R (Grid.sublist j s) (Grid.sublist j sᶜ)

/-- One equality for both halves, including the equal-length case and
repeated or identical input labels. -/
theorem complement (R : Grid.Table P) (j : Fin n → Key I) (s : Finset (Fin n)) :
    ordered R j s = ordered R j sᶜ := by
  unfold ordered Grid.outside
  rw [compl_compl,shifted_skew,smul_smul,block_degree,block_degree,cross_sign]

theorem sublist_empty (j : Fin n → Key I) :
    Grid.sublist j ∅ = [] := by simp [Grid.sublist,Probe.order]

theorem sublist_full (j : Fin n → Key I) :
    Grid.sublist j univ = List.ofFn j := by
  simp [Grid.sublist,Probe.order,List.ofFn_eq_map]

theorem sublist_nil (j : Fin n → Key I) (s : Finset (Fin n)) :
    Grid.sublist j s = [] ↔ s = ∅ := by
  rw [← List.length_eq_zero_iff,sublist_card,card_eq_zero]

/-- Each unlabelled partition into two blocks has exactly one
representative with the fixed position in its first block. -/
def unordered (R : Grid.Table P) (j : Fin n → Key I) (i : Fin n) : Arrays P :=
  ∑ s ∈ (univ : Finset (Finset (Fin n))).filter (fun s => i ∈ s), ordered R j s

theorem ordered_twice (R : Grid.Table P) (j : Fin n → Key I) (i : Fin n) :
    ∑ s, ordered R j s = unordered R j i + unordered R j i := by
  unfold unordered
  let D := (univ : Finset (Finset (Fin n)))
  rw [← Finset.sum_filter_add_sum_filter_not D (fun s => i ∈ s)]
  congr 1
  apply Finset.sum_bij (fun s _ => sᶜ)
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,mem_compl.mpr (mem_filter.mp hs).2⟩
  · exact fun _ _ _ _ h => compl_injective h
  · intro s hs
    refine ⟨sᶜ,mem_filter.mpr ⟨mem_univ _,?_⟩,compl_compl s⟩
    exact fun h => mem_compl.mp h (mem_filter.mp hs).2
  · exact fun s _ => complement R j s

theorem polarization (R : Grid.Table P) (j : Fin n → Key I) (i : Fin n) :
    (2:k)⁻¹ • ∑ s, ordered R j s = unordered R j i := by
  rw [ordered_twice R j i,← two_smul k,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

#print axioms block_degree
#print axioms cross_reverse
#print axioms shifted_skew
#print axioms complement
#print axioms ordered_twice
#print axioms polarization
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
