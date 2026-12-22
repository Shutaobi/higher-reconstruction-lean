import HigherReconstruction.OddRoofPolyConverge
import HigherReconstruction.OddRoofPolyPath
import HigherReconstruction.OddRoofPolyTime
/-! Evaluation of the actual inverse-limit polynomial interval in
both endpoints. No uniform choice of polynomial cutoff occurs in
the quotient statement. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] {W : ℕ} {d : ℤ} {m : ℕ}

def atTime (x : coeffSpace k I W d) (n : ℕ) : Pos k I W d :=
  ⟨x.val n,(show Stream W d x.val from x.property).pos n⟩

def endOne (x : coeffSpace k I W d) : Pos k I W d :=
  ⟨atOne x,(atOne_spec x).1⟩

theorem evaluate_zero (x : coeffSpace k I W d) (m : ℕ) :
    window k I W d m (atTime x 0) = polyAt x m 0 := rfl

def sumTerms (q : Terms k I W d m) : Trunc k I W d m := ∑ n ∈ q.support, q n

theorem evaluate_one (x : coeffSpace k I W d) (m : ℕ) :
    window k I W d m (endOne x) = sumTerms (polyAt x m) := by
  obtain ⟨N,hN⟩ := (atOne_spec x).2 m
  let p := polyAt x m
  let n := max N (p.support.sup id + 1)
  have e : window k I W d m (endOne x) =
      window k I W d m (∑ i ∈ Finset.range n, atTime x i) := by
    apply window_eq.mpr
    change atOne x - (∑ i ∈ Finset.range n, atTime x i).val ∈ space k I W d ((m:ℤ)+1)
    rw [Submodule.coe_sum]
    exact hN n (le_max_left _ _)
  rw [e,map_sum]
  change (∑ i ∈ Finset.range n, p i) = ∑ i ∈ p.support, p i
  symm
  apply Finset.sum_subset
  · intro i hi
    have hi' : i ≤ p.support.sup id := Finset.le_sup (f:=id) hi
    apply Finset.mem_range.mpr
    dsimp [n]
    omega
  intro i _ hi
  exact Finsupp.notMem_support_iff.mp hi

theorem end_unique (x : coeffSpace k I W d) {y : Pos k I W d}
    (h : ∀ n, window k I W d n y = sumTerms (polyAt x n)) : endOne x = y := by
  apply toLimit_injective
  apply Subtype.ext
  funext n
  exact (evaluate_one x n).trans (h n).symm

theorem atOne_eq (x : coeffSpace k I W d) (F : Poly k I) :
    AtOne W x.val F ↔ (endOne x).val = F := by
  have h : Stream W d x.val := x.property
  rw [← reaches_iff h]
  constructor
  · exact fun hf => reaches_unique (atOne_spec x).2 hf
  intro hf
  rw [← hf]
  exact (atOne_spec x).2

theorem endpoint_quotients (x : coeffSpace k I W d) (y : Pos k I W d) :
    AtOne W x.val y.val ↔
      ∀ n, window k I W d n y = sumTerms (polyAt x n) := by
  rw [atOne_eq]
  constructor
  · intro h
    have hy : endOne x = y := Subtype.ext h
    rw [← hy]
    exact evaluate_one x
  exact fun h => congrArg Subtype.val (end_unique x h)

#print axioms evaluate_zero
#print axioms evaluate_one
#print axioms end_unique
#print axioms atOne_eq
#print axioms endpoint_quotients
end HigherReconstruction.OddRoof.DiscChart.Weight
