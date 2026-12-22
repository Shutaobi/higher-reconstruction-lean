import HigherReconstruction.HRMarkedCFActualRankInversionBilinear31

/-! The relative vertex shuffle debit is the difference of the
actual degree prefixes, modulo an explicit even correction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical
variable {V : Type}

def cfActualRankPrefixBit31 (a : V → ℕ) (w u : V) : ℤ :=
  if a w < a u then 1 else 0

theorem cfActualRankInvPair_xor31 (a b : V → ℕ)
    (ha : Function.Injective a) (hb : Function.Injective b) (u w : V) :
    cfActualRankInvPair31 a b u w+cfActualRankInvPair31 a b w u =
      cfActualRankPrefixBit31 a w u + cfActualRankPrefixBit31 b w u -
        2*(cfActualRankPrefixBit31 a w u*cfActualRankPrefixBit31 b w u) := by
  by_cases h : u=w
  · subst w
    simp [cfActualRankInvPair31,cfActualRankPrefixBit31]
  · have x := lt_or_gt_of_ne (fun h' => h (ha h'))
    have y := lt_or_gt_of_ne (fun h' => h (hb h'))
    rcases x with hx|hx <;> rcases y with hy|hy <;>
      simp [cfActualRankInvPair31,cfActualRankPrefixBit31,hx,hy,not_lt.mpr hx.le,not_lt.mpr hy.le]

variable [Fintype V]

def cfActualRankPrefix31 (a : V → ℕ) (d : V → ℤ) (u : V) : ℤ :=
  ∑ w, cfActualRankPrefixBit31 a w u*d w

def cfActualRankPrefixOverlap31 (a b : V → ℕ) (d : V → ℤ) (u : V) : ℤ :=
  ∑ w, (cfActualRankPrefixBit31 a w u*cfActualRankPrefixBit31 b w u)*d w

theorem cfActualRankInvPrefixTerms31 (a b : V → ℕ)
    (ha : Function.Injective a) (hb : Function.Injective b) (d : V → ℤ) (u : V) :
    (∑ w, cfActualRankInvPair31 a b u w*d w) + (∑ w, cfActualRankInvPair31 a b w u*d w) =
      cfActualRankPrefix31 a d u + cfActualRankPrefix31 b d u - 2*cfActualRankPrefixOverlap31 a b d u := by
  simp only [cfActualRankPrefix31,cfActualRankPrefixOverlap31]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [← add_mul,cfActualRankInvPair_xor31 a b ha hb u w]
  ring

theorem cfActualRankInvPrefixDebit31 (a b : V → ℕ) (ha : Function.Injective a) (hb : Function.Injective b)
    (d : V → ℤ) (u : V) (q : ℤ) :
    cfActualRankInvBilinear31 a b d d -
      cfActualRankInvBilinear31 a b (cfActualRankDebit31 d u q) (cfActualRankDebit31 d u q) =
      q * (cfActualRankPrefix31 a d u - cfActualRankPrefix31 b d u) +
        2*(q*(cfActualRankPrefix31 b d u-cfActualRankPrefixOverlap31 a b d u)) := by
  rw [cfActualRankInv_debitBoth31,cfActualRankInvPrefixTerms31 a b ha hb d u]
  ring

#print axioms cfActualRankInvPair_xor31
#print axioms cfActualRankInvPrefixTerms31
#print axioms cfActualRankInvPrefixDebit31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
