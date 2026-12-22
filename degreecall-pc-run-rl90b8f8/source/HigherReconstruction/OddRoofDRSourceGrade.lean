import HigherReconstruction.OddRoofDRIntegerGrade
import HigherReconstruction.OddRoofDRLiteralSourceCoderivation

/-! An independent integer degree check on the literal Schouten
coderivation. This uses the actual adjacent contraction on a packed
source word, with its signed half-sum before passing to invariants. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
open Finset DiscChart SourcePair
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 150000
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (o : Weight.Labels I) {W m : ℕ} {p : ℤ}
local notation "A" => Mixed.Grade k I W 1
local notation "E" => sourceFamily k I W
local notation "π" => IndexedTensor.projection (k:=k) E

theorem contracted_letter (u : Fin (m+1) → Sigma A) (i j : Fin m) :
    (sourceWord o u i j).1 =
      (u (TargetCoBinary.eraseRight i j)).1 + (if j=i then (u i.succ).1+1 else 0) := by
  by_cases h : j=i
  · subst j
    rw [sourceWord,if_pos rfl,if_pos rfl,TargetCoBinary.eraseRight_left (le_refl i)]
    change (u i.castSucc).1+(u i.succ).1+1 = (u i.castSucc).1+((u i.succ).1+1)
    exact add_assoc _ _ _
  · simp only [sourceWord,if_neg h,add_zero,TargetCoBinary.eraseRight]

theorem contracted_degree (u : Fin (m+1) → Sigma A) (i : Fin m) :
    (∑ j, (sourceWord o u i j).1) = (∑ j, (u j).1)+1 := by
  simp only [contracted_letter,sum_add_distrib]
  have hs : (∑ j : Fin m, if j=i then (u i.succ).1+1 else 0) = (u i.succ).1+1 := by simp
  have h := Fin.sum_univ_succAbove (fun j => (u j).1) i.succ
  change (∑ j : Fin (m+1), (u j).1) =
    (u i.succ).1 + ∑ j : Fin m, (u (TargetCoBinary.eraseRight i j)).1 at h
  rw [hs,h]
  abel

variable [CharZero k]

theorem source_binary_grade {x : E (m+1)} (hx : x.val ∈ componentSpace A (m+1) p) :
    (asFixed o m x).val ∈ componentSpace A m (p+1) := by
  rw [asFixed_read]
  refine on_letters A A (orderedBinary o m) (fun q => q+1) ?_ hx
  intro d y
  let u : Fin (m+1) → Sigma A := fun i => ⟨d i,y i⟩
  change orderedBinary o m (packedTensor u) ∈ componentSpace A m ((∑ i, d i)+1)
  rw [ordered_at]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have e := pure_mem (k:=k) A (fun j => (sourceWord o u i j).1)
    (fun j => (sourceWord o u i j).2)
  rw [contracted_degree] at e
  exact e

theorem source_grade (x : sourceCarrier k I W)
    (hx : ∀ n, (π n x).val ∈ componentSpace A n p) (n : ℕ) :
    (π n (sourceDifferential o x)).val ∈ componentSpace A n (p+1) := by
  rw [← LinearMap.comp_apply,sourceDifferential,IndexedTensor.binaryDirect_read,
    LinearMap.comp_apply]
  exact source_binary_grade o (hx (n+1))

#print axioms contracted_degree
#print axioms source_binary_grade
#print axioms source_grade
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
