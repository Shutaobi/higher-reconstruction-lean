import HigherReconstruction.HRFormsCutOps
import HigherReconstruction.HRFormsShared
import HigherReconstruction.HRFormsResum

/-! The literal Taylor series at every cut, with no scalar divided out
of any coefficient. The zero-arity contribution is zero; terms past m
vanish. This identifies the finite polynomial used in resummation
with the previously constructed completed map, not an abstract push. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000
open Finset
variable [CharZero k] (o : Weight.Labels I) (T : Series P W)

def coeff (x : (polyOps k o W).Zero n) (m : ℕ) :
    ℕ → (hochOps P W).AtZero m n
  | 0 => 0
  | j+1 => fun f => (alignOut P W n (gradeZero f j)
      (totalRow T (fun _ : Fin (j+1) => 0) (Nat.succ_pos j) n f
        (fun _ => transport k o W n x))).val m

theorem coeff_high (x : (polyOps k o W).Zero n) (m j : ℕ) (h : m < j) :
    coeff o T x m j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    funext f
    apply alignOut_zero
    exact total_high T (fun _ : Fin (j+1) => 0) (Nat.succ_pos j) f
      (fun _ => transport k o W n x) h

theorem divided_coeff (x : (polyOps k o W).Zero n) (m j f : ℕ) :
    Resum.divided k (coeff o T x m) (j+1) f =
      (pointTerm T f (transport k o W n x) j).val m := rfl

theorem slice_sum (x : (polyOps k o W).Zero n) (m : ℕ) :
    (hochOps P W).slice (onForms o T x) m =
      ∑ j ∈ range (2*m+2), Resum.divided k (coeff o T x m) j := by
  funext f
  rw [Ops.slice,onForms_read,pointForm,Tower.sumCuts_at,Finset.sum_apply,
    sum_range_succ']
  have h0 : Resum.divided k (coeff o T x m) 0 f = 0 := by
    rw [Resum.divided,coeff,smul_zero,Pi.zero_apply]
  rw [h0,add_zero]
  simp only [divided_coeff]
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  exact pointTerm_high T f (transport k o W n x) m j
    (Nat.le_of_not_lt (fun h => hj (mem_range.mpr h)))

#print axioms coeff_high
#print axioms divided_coeff
#print axioms slice_sum
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
