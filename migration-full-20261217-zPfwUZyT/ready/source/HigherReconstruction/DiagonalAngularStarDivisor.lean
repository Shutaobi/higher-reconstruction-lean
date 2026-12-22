import HigherReconstruction.DiagonalAngularStarMultiplicity
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace Occurrence
/- The literal list has n! entries. Its distinct decorated words each
   occur μ times. Consequently the coefficient of each distinct word
   is μ/n!, i.e. the inverse multinomial, not a second 1/n! factor. -/
variable {P : Palette k I} {j : Weight.Key I} {G : Decorated P 0 n}

theorem actual_count (h : G ∈ raw P o j.s j.e n) :
    (raw P o j.s j.e n).count G = multiplicity j := by
  have u : Binding (fun _ => j) G := bound P o (fun _ => j) G h
  rw [raw_fixed o (j:=j) h,raw_count o u]

omit [CharZero k] in
theorem actual_length (j : Weight.Key I) (h : Weight.arity j.s j.e.degree = (n:ℤ)) :
    (raw B o j.s j.e n).length = n.factorial := by
  have e := raw_spec B o j n
  generalize raw B o j.s j.e n = l at e ⊢
  cases e with
  | off m b ne =>
    exact (ne (by exact_mod_cast h.symm.trans (Weight.CellLink.key_arity m b))).elim
  | on m b => rw [stars,List.length_map,Finset.length_toList,Finset.card_univ,
      Fintype.card_perm,Fintype.card_fin]

def distinctStars (j : Weight.Key I) (n : ℕ) := (raw B o j.s j.e n).toFinset

theorem grouped (j : Weight.Key I) (n : ℕ) {V : Type*} [AddCommMonoid V]
    (f : Decorated B 0 n → V) :
    ((raw B o j.s j.e n).map f).sum =
      multiplicity j • ∑ G ∈ distinctStars B o j n, f G := by
  rw [Finset.sum_list_map_count,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro G h
  rw [actual_count o (j:=j) (List.mem_toFinset.mp h)]

theorem factorization (j : Weight.Key I) (h : Weight.arity j.s j.e.degree = (n:ℤ)) :
    multiplicity j * (distinctStars B o j n).card = n.factorial := by
  have q := grouped B o j n (fun _ => (1:ℕ))
  rw [List.map_const',List.sum_replicate,actual_length B o j h,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at q
  exact q.symm

theorem cancel (j : Weight.Key I) (h : Weight.arity j.s j.e.degree = (n:ℤ)) :
    (multiplicity j:k) * (n.factorial:k)⁻¹ = ((distinctStars B o j n).card:k)⁻¹ := by
  have hm : (multiplicity j:k) ≠ 0 := Nat.cast_ne_zero.mpr (positive j).ne'
  rw [← factorization B o j h,Nat.cast_mul,mul_inv,← mul_assoc,
    mul_inv_cancel₀ hm,one_mul]

#print axioms actual_count
#print axioms grouped
#print axioms factorization
#print axioms cancel
end Occurrence

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

