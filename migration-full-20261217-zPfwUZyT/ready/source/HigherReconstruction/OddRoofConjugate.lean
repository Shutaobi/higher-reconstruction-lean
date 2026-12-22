import HigherReconstruction.OddRoofDG

/-! σ conjugation on the complete Taylor product. The Reynolds projection
allows us to deduce properties of the manuscript's even-output projection
on unrestricted cochains from literal restriction on σ-fixed cochains. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I T : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 600000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold

def conjugate : Module.End k (Co k (T × ℤ)) where
  toFun f w := koszulSign k (degree chargeQ w) • push id chargeQ (f w)
  map_add' f h := by funext w; simp [smul_add]
  map_smul' c f := by funext w; simp only [Pi.smul_apply,map_smul,smul_comm (koszulSign k _) c]; rfl

theorem conjugate_eval (f : Co k (T × ℤ)) (w : List (T × ℤ)) :
    conjugate f w = koszulSign k (degree chargeQ w) • push id chargeQ (f w) := rfl

theorem push_twice (x : Letters k (T × ℤ)) : push id chargeQ (push id chargeQ x) = x := by
  apply Finsupp.ext
  intro a
  rw [push_sign,push_sign,← mul_assoc,← koszulSign_add,show a.2+a.2 = 0+2*a.2 by ring,
    sign_even,sign_zero,one_mul]

theorem conjugate_twice (f : Co k (T × ℤ)) : conjugate (conjugate f) = f := by
  funext w
  rw [conjugate_eval,conjugate_eval,map_smul,push_twice,sign_smul_involutive]

theorem conjugate_eq (f h : Co k (T × ℤ)) :
    conjugate f = h ↔ rel id chargeQ 0 f h := by
  constructor
  · rintro rfl w
    rw [zero_add,List.map_id,conjugate_eval,sign_smul_involutive]
  · intro hf
    funext w
    rw [conjugate_eval,hf,zero_add,List.map_id,sign_smul_involutive]

theorem conjugate_rel (f : Co k (T × ℤ)) : rel id chargeQ 0 f (conjugate f) :=
  (conjugate_eq f _).mp rfl

theorem conjugate_support (f : Co k (T × ℤ)) (w : List (T × ℤ)) :
    (conjugate f w).support ⊆ (f w).support := by
  intro a ha
  rw [conjugate_eval] at ha
  have h := Finsupp.mem_support_iff.mp (Finsupp.support_smul ha)
  rw [push_sign] at h
  exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem conjugate_normal {f : Co k (T × ℤ)} {u : T × ℤ} (h : norm u f) :
    norm u (conjugate f) := by
  intro w hw
  rw [conjugate_eval,h w hw,map_zero,smul_zero]

theorem conjugate_grade {f : Co k (T × ℤ)} {g : T × ℤ → ℤ} {p : ℤ}
    (h : Characteristic.ArrayGraded g p f) : Characteristic.ArrayGraded g p (conjugate f) :=
  fun w a ha => h w a (conjugate_support f w ha)

variable [CharZero k]

def avg : Module.End k (Co k (T × ℤ)) :=
  (2:k)⁻¹ • (LinearMap.id + conjugate)

omit [CharZero k] in
theorem avg_eval (f : Co k (T × ℤ)) : avg f = (2:k)⁻¹ • (f + conjugate f) := rfl

omit [CharZero k] in
theorem avg_fixed (f : Co k (T × ℤ)) : Fixed (avg f) := by
  apply (conjugate_eq _ _).mp
  rw [avg_eval,map_smul,map_add,conjugate_twice,add_comm]

theorem avg_of_fixed {f : Co k (T × ℤ)} (hf : Fixed f) : avg f = f := by
  rw [avg_eval,(conjugate_eq _ _).mpr hf,← two_smul k f,inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

theorem avg_square (f : Co k (T × ℤ)) : avg (avg f) = avg f :=
  avg_of_fixed (avg_fixed f)

omit [CharZero k] in
theorem avg_support (f : Co k (T × ℤ)) (w : List (T × ℤ)) :
    (avg f w).support ⊆ (f w).support := by
  classical
  intro a ha
  rw [avg_eval,Pi.smul_apply,Pi.add_apply] at ha
  rcases Finset.mem_union.mp (Finsupp.support_add (Finsupp.support_smul ha)) with h|h
  · exact h
  · exact conjugate_support f w h

omit [CharZero k] in
theorem avg_grade {f : Co k (T × ℤ)} {g : T × ℤ → ℤ} {p : ℤ}
    (h : Characteristic.ArrayGraded g p f) : Characteristic.ArrayGraded g p (avg f) :=
  fun w a ha => h w a (avg_support f w ha)

variable (P : Palette k I)

theorem conjugate_differential (p : ℤ) (f : Co k (P.S × ℤ)) :
    conjugate (differential (wt true P.g) (mu₁ P) p f) =
      differential (wt true P.g) (mu₁ P) p (conjugate f) :=
  (conjugate_eq _ _).mpr ((conjugate_rel f).differentials (mu_fixed P) (fun _ => rfl) p)

theorem restrict_conjugate (f : Co k (P.S × ℤ)) : restrict P (conjugate f) = restrict P f := by
  funext w
  change P.basic.repr ((P.odd.repr.symm (conjugate f (w.map twice))).fst) = _
  rw [conjugate_eval,sign_twice,one_smul,decode_sigma,sigma_fst]
  rfl

theorem restrict_avg (f : Co k (P.S × ℤ)) : restrict P (avg f) = restrict P f := by
  rw [avg_eval,map_smul,map_add,restrict_conjugate,← two_smul k (restrict P f),
    inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

theorem restrict_any_grade {p : ℤ} {f : Co k (P.S × ℤ)}
    (gf : Characteristic.ArrayGraded (wt true P.g) p f) :
    Characteristic.ArrayGraded (wt false P.g) p (restrict P f) := by
  rw [← restrict_avg]
  exact restrict_grade P (avg_fixed f) (avg_grade gf)

theorem restrict_any_filtered {M s : ℤ} {f : Co k (P.S × ℤ)}
    (gf : Filtered P M s true f) : Filtered P M s false (restrict P f) := by
  rw [← restrict_avg]
  exact restrict_filtered P (avg_fixed f) (fun w a ha => gf _ _ (avg_support f w ha))

#print axioms conjugate_twice
#print axioms conjugate_differential
#print axioms avg_fixed
#print axioms avg_square
#print axioms restrict_avg
#print axioms restrict_any_grade
#print axioms restrict_any_filtered
end Taylor
end HigherReconstruction.OddRoof
