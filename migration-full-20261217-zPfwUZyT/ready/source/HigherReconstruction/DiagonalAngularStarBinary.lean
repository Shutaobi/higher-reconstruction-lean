import HigherReconstruction.DiagonalAngularStarTests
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

/- One odd derivative together with one Euler slot.  Its suspended
average has a MINUS involution in the first summand; the other sign
does not have to be inferred from its value on a coordinate. -/
def pair {X : Type*} (x y : X) (r : Fin 2) := if r = 0 then x else y

def pairCell (i : I) : Cell I 2 :=
  ⟨fun t => if t = none then 1 else if t = some i then 1 else 0,
    by simp, by rw [Fintype.sum_option]; simp⟩

theorem pair_count (i : I) : countColor (pair (some i) none) = (pairCell i).count := by
  funext t
  have h (w : Fin 2 → Option I) :
      countColor w t = ∑ r, if w r = t then (1:ℕ) else 0 := by
    rw [countColor,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [h,Fin.sum_univ_two]
  cases t <;> simp [pair,pairCell,Small.Cell.count,eq_comm]

theorem pair_key (i : I) (r : ℤ) :
    key (pairCell i) (r+1,∅) = ⟨{none},r,Finsupp.single i 1⟩ := by
  have h : Weight.CellLink.idx (pairCell i) = Finsupp.single i 1 := by
    ext j
    rw [Weight.CellLink.idx_apply,Finsupp.single_apply]
    simp [pairCell,Small.Cell.count,eq_comm]
  rw [key,h]
  simp [Small.Cell.count,pairCell,Weight.CellLink.tag,Finset.insertNone]

theorem first_order (i : I) (x y : Exterior k I) :
    signedOrder B (pair (some i) none) (letterTensor (pair x y)) =
      -(D k i (grade x)) * euler B y := by
  rw [ordered_apply,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero,
    List.prod_cons,List.prod_cons,List.prod_nil,mul_one]
  simp [later,Fin.sum_univ_two,pair,periodFlag,signedRead,gradeQ_norm,
    trueRead,reducedEuler_norm,reducedTheta_norm,same_theta]

theorem second_order (i : I) (x y : Exterior k I) :
    signedOrder B (pair none (some i)) (letterTensor (pair x y)) =
      euler B x * D k i y := by
  rw [ordered_apply,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero,
    List.prod_cons,List.prod_cons,List.prod_nil,mul_one]
  simp [later,Fin.sum_univ_two,pair,periodFlag,signedRead,
    trueRead,reducedEuler_norm,reducedTheta_norm,same_theta]

theorem binary (i : I) (x y : Exterior k I) :
    average B (pairCell i).word (letterTensor (pair x y)) =
      (2:k)⁻¹ • (-(D k i (grade x)) * euler B y + euler B x * D k i y) := by
  have ss : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1,Equiv.swap 0 1} := by decide
  have ns : (1:Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have sw : pair (some i) none ∘ Equiv.swap 0 1 = pair none (some i) := by
    funext j
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl <;> simp [pair]
  obtain ⟨π,hπ⟩ := (pairCell i).permutes _ (pair_count i)
  rw [← average_reorder B _ π,← hπ,average,LinearMap.smul_apply,LinearMap.sum_apply,ss,
    Finset.sum_pair ns,sw]
  change _ • (signedOrder B (pair (some i) none) (letterTensor (pair x y)) + _) = _
  rw [first_order,second_order,show (Nat.factorial 2:k) = 2 by norm_num [Nat.factorial]]

#print axioms pair_count
#print axioms pair_key
#print axioms first_order
#print axioms second_order
#print axioms binary

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

