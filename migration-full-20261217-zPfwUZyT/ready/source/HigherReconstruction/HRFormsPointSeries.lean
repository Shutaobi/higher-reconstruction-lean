import HigherReconstruction.HRFormsCutSum
import HigherReconstruction.HRFormsTotal

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r m n l f : ℕ}

theorem profile_high (T : Series P W) (t : Fin r → ℤ) (h : 0<r)
    (u : Profiles r f) (x : ∀ i, TotalInputs k I W t n i) (hm : m<r) :
    (profileRow T t h n u x).val m = 0 := by
  rw [profile_at]
  apply alignOut_zero
  exact completed_vanish T (t-extDegrees u) (extDegrees u) h hm
    (fun i => x i (u.val i).val)

theorem total_high (T : Series P W) (t : Fin r → ℤ) (h : 0<r) (f : ℕ)
    (x : ∀ i, TotalInputs k I W t n i) (hm : m<r) :
    (totalRow T t h n f x).val m = 0 := by
  change HRForms.project (U:=Forms k n) (towerOut P W ((∑ i, t i)-f)) (downOut P W ((∑ i, t i)-f)) m (totalRow T t h n f x) = 0
  rw [totalRow,MultilinearMap.sum_apply,map_sum]
  exact Finset.sum_eq_zero fun u _ => profile_high T t h u x hm

abbrev TotalZero (k I : Type) [Field k] [DecidableEq I] (W n : ℕ) :=
  ∀ a, InputGrade k I W 0 n a

def zeroPull (θ : Fin (l+1) → Fin (n+1)) (x : TotalZero k I W n) : TotalZero k I W l :=
  fun a => changeForm (U:=↥(piece k n a)) (V:=↥(piece k l a))
    (towerIn k I W (0-a)) (downIn k I W (0-a)) (pullPiece k θ a) (x a)

variable (T : Series P W)

theorem gradeZero (f j : ℕ) : (∑ _ : Fin (j+1), (0:ℤ))-f = -(f:ℤ) := by simp

def pointTerm (f : ℕ) (x : TotalZero k I W n) (j : ℕ) : OutDegree P W (-(f:ℤ)) n :=
  ((Nat.factorial (j+1):k)⁻¹) • alignOut P W n (gradeZero f j)
    (totalRow T (fun _ : Fin (j+1) => 0) (Nat.succ_pos j) n f (fun _ => x))

theorem pointTerm_high (f : ℕ) (x : TotalZero k I W n) (m j : ℕ) (hm : m ≤ j) :
    (pointTerm T f x j).val m = 0 := by
  change HRForms.project (U:=Forms k n) (towerOut P W (-(f:ℤ))) (downOut P W (-(f:ℤ))) m (pointTerm T f x j) = 0
  rw [pointTerm,map_smul]
  apply smul_eq_zero_of_right
  apply alignOut_zero
  exact total_high T (fun _ : Fin (j+1) => 0) (Nat.succ_pos j) f (fun _ => x)
    (Nat.lt_succ_of_le hm)

theorem pointTerm_pull (θ : Fin (l+1) → Fin (n+1)) (f : ℕ)
    (x : TotalZero k I W n) (j : ℕ) :
    changeForm (U:=Forms k n) (V:=Forms k l) (towerOut P W (-(f:ℤ))) (downOut P W (-(f:ℤ))) (pull k θ).toLinearMap (pointTerm T f x j) =
      pointTerm T f (zeroPull θ x) j := by
  rw [pointTerm,pointTerm,map_smul,alignOut_pull,total_pull]
  rfl

def pointForm (f : ℕ) (x : TotalZero k I W n) : OutDegree P W (-(f:ℤ)) n :=
  Tower.sumCuts (G:=arrays P W (-(f:ℤ))) (pointTerm T f x) (pointTerm_high T f x)

theorem pointForm_pull (θ : Fin (l+1) → Fin (n+1)) (f : ℕ) (x : TotalZero k I W n) :
    changeForm (U:=Forms k n) (V:=Forms k l) (towerOut P W (-(f:ℤ))) (downOut P W (-(f:ℤ))) (pull k θ).toLinearMap (pointForm T f x) =
      pointForm T f (zeroPull θ x) :=
  Tower.sumCuts_post (G:=arrays P W (-(f:ℤ))) (pull k θ).toLinearMap
    (pointTerm T f x) (pointTerm T f (zeroPull θ x))
    (pointTerm_high T f x) (pointTerm_high T f (zeroPull θ x)) (pointTerm_pull T θ f x)


#print axioms total_high
#print axioms pointTerm_high
#print axioms pointForm_pull
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
