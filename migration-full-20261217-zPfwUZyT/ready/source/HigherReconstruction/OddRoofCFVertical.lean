import HigherReconstruction.OddRoofCFControl
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} 

namespace Control
open HigherReconstruction.FormalSeriesPartial


omit [Fintype I] [DecidableEq I] in
theorem eu_mon (r : ℤ) (f : MvPowerSeries I k) :
    uEuler (mon r f) = (r:k) • mon r f := by
  rw [uEuler_mon]
  have e : (r:MvPowerSeries I k) * f = (r:k) • f := by
    rw [Algebra.smul_def,map_intCast]
  rw [e]
  exact map_smul (Finsupp.lsingle r : MvPowerSeries I k →ₗ[k] La k I) (r:k) f

omit [Fintype I] in
theorem du_mon (s : Finset (Option I)) (r : ℤ) (f : MvPowerSeries I k) :
    du (blade s (mon r f)) = (r:k) • blade s (mon (r-1) f) := by
  rw [du_blade,eu_mon,mul_smul_comm,up,Weight.monomial_prod,one_mul,
    show -1+r=r-1 by omega,Weight.blade_scale]

omit [Fintype I] in
theorem du_at_zero (s : Finset (Option I)) (f : MvPowerSeries I k) :
    du (blade s (mon 0 f)) = 0 := by
  rw [du_mon,Int.cast_zero,zero_smul]

omit [Fintype I] in
theorem d_pure (k : Type) [Field k] (i : I) (s : Finset (Option I)) (r : ℤ) :
    dL (some i) (blade s (up k I r)) = 0 := by
  rw [d_blade,applyCoordinate,up,dx_mon]
  simp [mon]

theorem vertical_row (o : Labels I) (k : Type) [Field k] (p : ℤ)
    (s : Finset (Option I)) (r t : ℤ) :
    muTau o p (blade {none} (up k I r)) (blade s (up k I t)) =
      (t:k) • blade s (up k I (r+(t-1))) := by
  rw [muTau_split,contract_one]
  simp only [d_pure,Weight.zero_wedge,Finset.sum_const_zero,smul_zero,add_zero]
  rw [up,up,du_mon,map_smul,mul_left,Weight.monomial_prod,one_mul]
  rfl

theorem eta_forward (o : Labels I) (k : Type) [Field k] (r t : ℤ) :
    muTau o (deg (label (I:=I) none r)+1) (ordinary k o (label none r))
      (ordinary k o (label none t)) =
      ((t+1:ℤ):k) • ordinary k o (label none (r+t)) := by
  rw [at_eta,at_eta,at_eta,vertical_row,
      show r+1+(t+1-1)=r+t+1 by omega]

theorem eta_both (o : Labels I) (k : Type) [Field k] (r t : ℤ) :
    bilateral o (deg (label (I:=I) none r)+1) (deg (label (I:=I) none t)+1)
      (ordinary k o (label none r)) (ordinary k o (label none t)) =
      ((t-r:ℤ):k) • ordinary k o (label none (r+t)) := by
  have h : χ k ((deg (label (I:=I) none r)+1)*(deg (label (I:=I) none t)+1)) = -1 := by
    simp only [deg,Weight.deg,label,card_singleton,Nat.cast_one,add_sub_cancel_right]
    rw [Weight.χ,if_neg]
    rw [show (2*r+1)*(2*t+1) = 2*(2*r*t+r+t)+1 by ring]
    omega
  rw [bilateral,eta_forward,eta_forward,h,add_comm t r,Weight.negPoly,one_smul,
      ← sub_eq_add_neg]
  have e : ((t+1:ℤ):k) - ((r+1:ℤ):k) = ((t-r:ℤ):k) := by
    rw [← Int.cast_sub,show t+1-(r+1)=t-r by omega]
  exact (sub_smul ((t+1:ℤ):k) ((r+1:ℤ):k) (ordinary k o (label none (r+t)))).symm.trans
    (congrArg (· • ordinary k o (label none (r+t))) e)

theorem eta_collision (o : Labels I) (k : Type) [Field k] :
    muTau o 1 (ordinary k o (label none 0)) (ordinary k o (label none 0)) =
        ordinary k o (label none 0) ∧
    bilateral o 1 1 (ordinary k o (label none 0)) (ordinary k o (label none 0)) = 0 := by
  have h₁ := eta_forward o k 0 0
  have h₂ := eta_both o k 0 0
  simp only [zero_add,Int.cast_one,one_smul,sub_self,Int.cast_zero,zero_smul,deg,
    Weight.deg,label,card_singleton,Nat.cast_one,mul_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

#print axioms eu_mon
#print axioms du_mon
#print axioms du_at_zero
#print axioms d_pure
#print axioms vertical_row
#print axioms eta_forward
#print axioms eta_both
#print axioms eta_collision
end Control
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
