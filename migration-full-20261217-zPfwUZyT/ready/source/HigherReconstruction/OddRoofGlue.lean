import HigherReconstruction.OddRoofEndpoints
import HigherReconstruction.OddRoofPathSupport

/-! Averaged prism on the actual full normalized cochain complex. The
operator Glue is chain homotopic to the identity. On fixed inputs, its
restriction is unchanged and it kills the kernel of restriction. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

def hom (p : ℤ) : Module.End k (Arrays P) :=
  (2:k)⁻¹ • (H P p false + H P p true)

theorem hom_eval (p : ℤ) (f : Arrays P) :
    hom P p f = (2:k)⁻¹ • (H P p false f + H P p true f) := rfl

theorem hom_mem {p : ℤ} {f : Arrays P} (hf : f ∈ oddC P p) :
    hom P p f ∈ oddC P (p-1) :=
  (oddC P (p-1)).smul_mem _ ((oddC P (p-1)).add_mem (H_mem P hf) (H_mem P hf))

def glue (p : ℤ) : Module.End k (Arrays P) :=
  LinearMap.id -
    ((δ (d P) (p-1)).comp (hom P p) + (hom P (p+1)).comp (δ (d P) p))

theorem glue_eval (p : ℤ) (f : Arrays P) :
    glue P p f = f - (δ (d P) (p-1) (hom P p f) + hom P (p+1) (δ (d P) p f)) := rfl

theorem glue_mem {p : ℤ} {f : Arrays P} (hf : f ∈ oddC P p) :
    glue P p f ∈ oddC P p := by
  rw [glue_eval]
  apply (oddC P p).sub_mem hf
  apply (oddC P p).add_mem
  · have h := (odd_unit P).stable (hom_mem P hf)
    rwa [sub_add_cancel] at h
  · have h := hom_mem P ((odd_unit P).stable hf)
    rwa [add_sub_cancel_right] at h

theorem glue_chain {p : ℤ} {f : Arrays P} (hf : f ∈ oddC P p) :
    δ (d P) p (glue P p f) = glue P (p+1) (δ (d P) p f) := by
  have h := δ_square (d P) (hom_mem P hf).2
  rw [sub_add_cancel] at h
  rw [glue_eval,glue_eval,map_sub,map_add,h,zero_add,add_sub_cancel_right,
    δ_square (d P) hf.2,map_zero,add_zero]

theorem sum_formula {p : ℤ} {f : Arrays P} (gf : ArrayGraded (gr P) p f) (w : List (E P)) :
    (δ (d P) (p-1) (H P p false f) w + H P (p+1) false (δ (d P) p f) w) +
    (δ (d P) (p-1) (H P p true f) w + H P (p+1) true (δ (d P) p f) w) =
    (f w - terminal P p false (Twist.eps f) w) + (f w - terminal P p true (Twist.eps f) w) := by
  have z : (d P).d = 0 := rfl
  have e (i : Bool) : δ (d P) (p-1) (H P p i f) w =
      boundary (d P) (p-1) (J P p i (Twist.eps f)) (word w) := by
    rw [← Twist.eps_word (δ _ _ _),Twist.eps_δ _ z (H_grade P gf),H_linear]
  have j := both P p (Twist.eps f) w
  rw [Twist.eps_word] at j
  rw [e,e,H_eval,H_eval,Twist.eps_δ _ z gf,Twist.eps_δ _ z gf]
  exact j

theorem glue_formula {p : ℤ} {f : Arrays P} (gf : ArrayGraded (gr P) p f) (w : List (E P)) :
    glue P p f w = f w - (2:k)⁻¹ •
      ((f w - terminal P p false (Twist.eps f) w) +
       (f w - terminal P p true (Twist.eps f) w)) := by
  rw [glue_eval,hom_eval,hom_eval,map_smul,map_add,← smul_add,Pi.sub_apply,Pi.smul_apply,
    Pi.add_apply,Pi.add_apply,Pi.add_apply,add_add_add_comm,sum_formula P gf]

theorem glue_zero {p : ℤ} {f : Arrays P} (hf : f ∈ plusC P p) (hz : restrict P f = 0) :
    glue P p f = 0 := by
  have hs := mem_fixed.mp hf.2
  funext w
  rw [glue_formula P hf.1.2,terminal_zero P _ _ hs hz,terminal_zero P _ _ hs hz,
    sub_zero,← two_smul k (f w),inv_smul_smul₀ (by norm_num : (2:k) ≠ 0),sub_self]
  rfl

theorem glue_even {p : ℤ} {f : Arrays P} (hf : f ∈ plusC P p) (w : List (E P)) :
    glue P p f (w.map Taylor.twice) = f (w.map Taylor.twice) := by
  rw [glue_formula P hf.1.2,terminal_even_zero P hf.1.2,terminal_even_one P _ (mem_fixed.mp hf.2),
    sub_self,add_zero,smul_zero,sub_zero]

theorem glue_restrict {p : ℤ} {f : Arrays P} (hf : f ∈ plusC P p) :
    restrict P (glue P p f) = restrict P f := by
  funext w
  change P.basic.repr ((P.odd.repr.symm (glue P p f (w.map Taylor.twice))).fst) = _
  rw [glue_even P hf]
  rfl

theorem glue_congr {p : ℤ} {f t : Arrays P} (hf : f ∈ plusC P p) (ht : t ∈ plusC P p)
    (e : restrict P f = restrict P t) : glue P p f = glue P p t := by
  have h := glue_zero P ((plusC P p).sub_mem hf ht) (by rw [map_sub,e,sub_self])
  rwa [map_sub,sub_eq_zero] at h

#print axioms hom_mem
#print axioms glue_mem
#print axioms glue_chain
#print axioms glue_formula
#print axioms glue_zero
#print axioms glue_restrict
#print axioms glue_congr
end Prism
end Taylor
end HigherReconstruction.OddRoof
