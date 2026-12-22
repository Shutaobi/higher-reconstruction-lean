import HigherReconstruction.OddRoofFunctional

/-! Homotopy equivalences for all linear test inequalities simultaneously.
For the cohomological test parameter c the differential shifts lower
bounds by -c and either homotopy by +c. For c=0 all maps preserve every
threshold, not merely the associated graded. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}

variable [CharZero k]

theorem bound_K (hf : Bound P true c i a s f) :
    Bound P true c i a (s+c) (K P f) := by
  intro w z hz
  obtain ⟨l,r,rfl,h⟩ := K_origin P hz
  have e := hf _ _ h
  rw [value,(same_changes P l r z).1,(same_changes P l r z).2,List.length_append,
    List.length_cons,Nat.cast_add,Nat.cast_succ] at e
  rw [value,List.length_append,Nat.cast_add]
  linarith

theorem bound_H (hf : Bound P true c i a s f) (p : ℤ) (j : Bool) :
    Bound P true c i a (s+c) (H P p j f) := by
  intro w z hz
  obtain ⟨l,r,rfl,h⟩ := H_origin P hz
  have e := hf _ _ h
  rw [value,(same P j l r z).1,(same P j l r z).2,marked,List.length_append,
    List.length_cons,length_labels,Nat.cast_add,Nat.cast_succ] at e
  rw [value,List.length_append,Nat.cast_add]
  linarith

theorem bound_hom (hf : Bound P true c i a s f) (p : ℤ) :
    Bound P true c i a (s+c) (hom P p f) := by
  rw [hom_eval]
  exact ((bound_H P hf p false).add (bound_H P hf p true)).smul _

theorem bound_glue (hf : Bound P true c i a s f) (p : ℤ) :
    Bound P true c i a s (glue P p f) := by
  have l := bound_oddD P (bound_hom P hf p) (p-1)
  have r := bound_hom P (bound_oddD P hf p) (p+1)
  rw [add_sub_cancel_right] at l
  rw [sub_add_cancel] at r
  rw [glue_eval]
  exact hf.sub (l.add r)

theorem bound_back (hf : Bound P false c i a s f) (p : ℤ) :
    Bound P true c i a s (back P p f) := by
  rw [back_eval]
  exact bound_avg P (bound_glue P (bound_sparse P hf) p)

theorem bound_fixedH (hf : Bound P true c i a s f) (p : ℤ) :
    Bound P true c i a (s+c) (fixedH P p f) := by
  rw [fixedH_eval]
  exact bound_avg P (bound_hom P hf p)

theorem bound_totalH (hf : Bound P true c i a s f) (p : ℤ) :
    Bound P true c i a (s+c) (totalH P p f) := by
  rw [totalH_eval]
  exact (bound_K P hf).add (bound_fixedH P (bound_avg P hf) p)

#print axioms bound_K
#print axioms bound_H
#print axioms bound_glue
#print axioms bound_back
#print axioms bound_fixedH
#print axioms bound_totalH
end Prism
end Taylor
end HigherReconstruction.OddRoof
