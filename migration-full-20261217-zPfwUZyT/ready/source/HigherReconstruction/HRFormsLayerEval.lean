import HigherReconstruction.HRFormsFiniteCuts
import HigherReconstruction.HRFormsComposed

/-! Filtered inverse-limit test for the same actual MC map:
the output at cut m is obtained by feeding *only* the finite product
at the input cut m to the raw window polynomial. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n : ℕ}
set_option maxHeartbeats 550000

theorem undo_degree (A : Ops k) {d e : ℤ} (h : d=e) (z : A.Layer m n d) :
    A.regrade m n h.symm (A.regrade m n h z) = z := by
  subst e; rfl

variable (o : Weight.Labels I)
def feed (v : (polyOps k o W).SectionAt n m) : AllIn k I W m n 0 :=
  fun a => (polyOps k o W).regrade m n (show -(a:ℤ)+1 = 0-a+1 by omega)
    ((polyOps k o W).showCut v a)

variable [CharZero k]
theorem feed_at (x : (polyOps k o W).Zero n) (m : ℕ) :
    feed o (((polyOps k o W).completed n x).val m) = baseInput o x m := by
  funext a
  rw [feed,Ops.show_completed,source_slice]
  exact undo_degree _ (show 0-(a:ℤ)+1 = -(a:ℤ)+1 by omega) _

variable (T : Series P W)

def layerCoeff (v : (polyOps k o W).SectionAt n m) :
    ℕ → (hochOps P W).AtZero m n
  | 0 => 0
  | j+1 => fun f => moveOutput P W m n (gradeZero f j)
      (cutRow T (fun _ : Fin (j+1) => 0) (Nat.succ_pos j) m n f (fun _ => feed o v))

theorem layerCoeff_at (x : (polyOps k o W).Zero n) (m : ℕ) :
    layerCoeff o T (((polyOps k o W).completed n x).val m) = coeff o T x m := by
  funext j
  cases j with
  | zero => rfl
  | succ r =>
    funext f
    rw [layerCoeff,feed_at,Pieces.coeff_raw]

def layerFormula (v : (polyOps k o W).SectionAt n m) : (hochOps P W).AtZero m n :=
  ∑ j ∈ Finset.range (m+1), Resum.divided k (layerCoeff o T v) j

theorem layer_at (x : (polyOps k o W).Zero n) (m : ℕ) :
    (hochOps P W).showCut (((hochOps P W).completed n (onForms o T x)).val m) =
      layerFormula o T (((polyOps k o W).completed n x).val m) := by
  rw [Ops.show_completed,slice_sum,layerFormula,layerCoeff_at]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hj
  have h : m<j := Nat.le_of_not_lt (fun h => hj (Finset.mem_range.mpr h))
  rw [Resum.divided,coeff_high o T x m j h,smul_zero]

theorem mc_cut (hs : Swap T) (hc : Core T o) (x : (polyMC k o W).obj n) (m : ℕ) :
    (hochOps P W).showCut
      (((hochOps P W).completed n ((mcMap o T hs hc).app n x).val).val m) =
    layerFormula o T (((polyOps k o W).completed n x.val).val m) :=
  layer_at o T x.val m

#print axioms feed_at
#print axioms layerCoeff_at
#print axioms layer_at
#print axioms mc_cut
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
