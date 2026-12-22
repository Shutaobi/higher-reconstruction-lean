import HigherReconstruction.OddRoofOrigins
import HigherReconstruction.OddRoofPathFaces

/-! Both terminal contributions recover the original coefficient on
even inputs. On general words, each terminal reads only an all-even
word. Thus a fixed cochain in the kernel of literal restriction has
zero terminal terms; π is never assumed multiplicative. -/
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

theorem framed_even_zero (w : List (E P)) :
    framed P false (w.map Taylor.twice) =
      koszulSign k (degree (gr P) (w.map Taylor.twice)) • word (w.map Taylor.twice) := by
  induction w with
  | nil => simp [framed,degree,sign_zero,word_nil]
  | cons a w ih =>
    have h : first false (Taylor.twice a) = false := turn_even false a.2
    have t : degree (gr P) (Taylor.twice a :: w.map Taylor.twice) =
        gr P (Taylor.twice a) + degree (gr P) (w.map Taylor.twice) := rfl
    rw [List.map_cons,framed,h,ih,Y_even_left,map_smul,smul_mul_assoc,mul_smul_comm,t,
      koszulSign_add,mul_smul,basis_cons]

theorem framed_even_one (w : List (E P)) :
    framed P true (w.map Taylor.twice) = word (w.map Taylor.twice) := by
  induction w with
  | nil => rw [List.map_nil,framed,word_nil]
  | cons a w ih =>
    have h : first true (Taylor.twice a) = true := turn_even true a.2
    rw [List.map_cons,framed,h,ih,Y_even_right,basis_cons]

theorem terminal_zero (p : ℤ) (i : Bool) {f : Taylor.Co k (E P)} (hf : Fixed f)
    (hz : restrict P f = 0) (w : List (E P)) : terminal P p i (Twist.eps f) w = 0 := by
  obtain ⟨l,hl⟩ := even_labels i w
  have h := strict P hf l
  rw [deg_zero,zero_add,sign_zero,one_smul,hz,Pi.zero_apply,map_zero] at h
  rw [terminal,framed_eq,hl,map_smul,Twist.eps_word,←h,smul_zero,map_zero,map_zero,
    LinearMap.zero_apply,map_zero]

theorem terminal_even_zero {p : ℤ} {f : Taylor.Co k (E P)} (gf : ArrayGraded (gr P) p f)
    (w : List (E P)) :
    terminal P p false (Twist.eps f) (w.map Taylor.twice) = f (w.map Taylor.twice) := by
  let n := degree (gr P) (w.map Taylor.twice)
  have l : ∀ x, (d P).mul (qi P false) x = x := (odd_unit P).left
  have r : ∀ x, (d P).mul x (q P false) = x := (odd_unit P).right
  rw [terminal,(even_fixed false w).2,r,framed_even_zero,map_smul,Twist.eps_word,map_smul,
    theta_grade 1 (show Grade (gr P) (n+p) (f (w.map Taylor.twice)) from gf _),
    F_eq,l,one_mul,show bit false = 0 from rfl,smul_smul,smul_smul,
    ← koszulSign_add,← koszulSign_add]
  change koszulSign k ((p+1)*(0-1)+n+(n+p+1)) • _ = _
  rw [show (p+1)*(0-1)+n+(n+p+1) = 0+2*n by ring,sign_even,sign_zero,one_smul]

theorem terminal_even_one (p : ℤ) {f : Taylor.Co k (E P)} (hf : Fixed f)
    (w : List (E P)) :
    terminal P p true (Twist.eps f) (w.map Taylor.twice) = f (w.map Taylor.twice) := by
  rw [terminal,(even_fixed true w).2,framed_even_one,Twist.eps_word,
    F_eq,show bit true = 1 from rfl,sub_self,mul_zero,sign_zero,one_smul]
  change (innerUnit P).R ((dg₁ P).mul (θ (gr P) 1 _) (innerUnit P).q) = _
  rw [Twist.UnitTwist.turn,(fixed_iff _).mp hf,sign_twice,one_smul]

#print axioms terminal_zero
#print axioms terminal_even_zero
#print axioms terminal_even_one
end Prism
end Taylor
end HigherReconstruction.OddRoof
