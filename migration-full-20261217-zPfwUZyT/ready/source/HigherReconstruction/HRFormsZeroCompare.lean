import HigherReconstruction.HRFormsPointDegree
import HigherReconstruction.HRFormsDiagonal

/-! Read the f=0 exterior component of the total-degree-zero series.
Every arity profile has a unique zero component. In particular a
constant scalar simplex returns the original Series.star diagonal. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n : ℕ}

def onlyZero (r : ℕ) : Profiles r 0 := ⟨fun _ => 0,by simp⟩

theorem profileZero (r : ℕ) (u : Profiles r 0) : u = onlyZero r :=
  Subtype.ext (funext fun i => Fin.ext (show (u.val i).val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (u.val i).isLt)))

theorem total_zeroProfile (T : Series P W) {r : ℕ} (t : Fin r → ℤ) (h : 0 < r) :
    totalRow T t h n 0 = profileRow T t h n (onlyZero r) := by
  rw [totalRow,Finset.sum_eq_single_of_mem (onlyZero r) (Finset.mem_univ _)]
  exact fun u _ ne => False.elim (ne (profileZero r u))

theorem align_comp {p q d : ℤ} (e : p=q) (b : q=d) (y : OutDegree P W p n) :
    alignOut P W n b (alignOut P W n e y) = alignOut P W n (e.trans b) y := by
  subst q; subst d; rfl

theorem align_at {p q : ℤ} (e : p=q) (y : OutDegree P W p n) (m : ℕ) :
    (alignOut P W n e y).val m =
      (identify P W m (congrArg (fun z : ℤ => z+1) e)).rTensor (Forms k n) (y.val m) := by
  subst q
  change y.val m = (LinearMap.id : Module.End k (towerOut P W p m)).rTensor (Forms k n) (y.val m)
  rw [LinearMap.rTensor_id_apply]

def unitInput (n : ℕ) (u : Weight.Pos k I W 1) : InputGrade k I W 0 n 0 :=
  (vectors k I W 0).pureSection (fun b => Weight.window k I W 1 b u)
    (fun _ _ _ => rfl) (unitForm k n)

variable (T : Series P W) (x : TotalZero k I W n) (u : Weight.Pos k I W 1)

theorem pointTerm_zero (hx : x 0 = unitInput n u) (j m : ℕ) :
    (pointTerm T 0 x j).val m = ((Nat.factorial (j+1):k)⁻¹) • constantAt T u j m n := by
  change HRForms.project (U:=Forms k n) _ (downOut P W (-((0:ℕ):ℤ))) m
    (pointTerm T 0 x j) = _
  rw [pointTerm,map_smul,total_zeroProfile,profile_at,align_comp]
  let F := coded T (zeros (j+1)) (Nat.succ_pos j)
  let eq : (∑ i, zeros (j+1) i) = 0 := by simp [zeros]
  change ((Nat.factorial (j+1):k)⁻¹) • ((alignOut P W n eq (F.complete (zeros (j+1)) (zeros (j+1)) n
    (fun _ => x 0))).val m) = _
  rw [align_at,hx]
  rfl

variable [CharZero k]

theorem pointForm_zero (hx : x 0 = unitInput n u) (m : ℕ) :
    (pointForm T 0 x).val m =
      (layer P .even (W:ℤ) 1 m).mkQ (vertexValue T u) ⊗ₜ[k] (1 : Forms k n) := by
  rw [pointForm,Tower.sumCuts_at,← diagonal]
  exact Finset.sum_congr rfl fun j _ => pointTerm_zero T x u hx j m

#print axioms total_zeroProfile
#print axioms align_at
#print axioms pointTerm_zero
#print axioms pointForm_zero
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
