import HigherReconstruction.OddRoofCFVertical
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


omit [Fintype I] in
theorem derivative_vector (k : Type) [Field k] (i j : I) :
    coordDeriv (R:=k) j (MvPowerSeries.monomial (bump i) (1:k)) =
      if j=i then 1 else 0 := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_partial,MvPowerSeries.coeff_monomial]
  by_cases h : j=i
  · subst j
    by_cases z : m=0
    · subst m
      simp [MvPowerSeries.coeff_one]
    have e : m + bump i ≠ bump i := by
      intro he
      exact z (add_right_cancel (he.trans (zero_add _).symm))
    rw [if_neg e,if_pos rfl,MvPowerSeries.coeff_one,if_neg z,mul_zero]
  have e : m + bump j ≠ bump i := by
    intro he
    have h' := congrArg (fun m : I →₀ ℕ => m j) he
    dsimp only at h'
    rw [Finsupp.add_apply,bump_here,bump_other h] at h'
    omega
  rw [if_neg e,if_neg h,mul_zero,map_zero]

omit [Fintype I] in
theorem derivative_at_vector (o : Labels I) (k : Type) [Field k] (i j : I) :
    dL (some j) (ordinary k o (vector i)) =
      if j=i then blade ∅ 1 else 0 := by
  rw [at_vector,d_blade,applyCoordinate,dx_mon,derivative_vector]
  split
  · rfl
  rw [show mon 0 (0:MvPowerSeries I k) = 0 from Finsupp.single_zero _,Weight.blade_zero]

theorem hit_theta (o : Labels I) (k : Type) [Field k] (i j : I) :
    muTau o 0 (ordinary k o (vector i)) (ordinary k o (label (some j) 0)) =
      if j=i then -ordinary k o (constant I 0) else 0 := by
  rw [muTau_split,at_theta,at_constant,up_zero]
  have z : contractL o none (ordinary k o (vector i)) = 0 := by
    rw [at_vector,Weight.absent o (notMem_empty _)]
  rw [z,Weight.zero_wedge,zero_add,sum_eq_single_of_mem j (mem_univ _)]
  · rw [contract_one,derivative_at_vector,show χ k (0-1) = -1 from if_neg (by decide),
      Weight.negPoly,one_smul]
    split
    · rw [mul_left,one_mul]
    rw [Weight.zero_wedge,neg_zero]
  intro c _ hc
  rw [source_off o (some c) (some j) _ (fun e => hc (Option.some.inj e)),
    Weight.wedge_zero]

theorem reverse_theta (o : Labels I) (k : Type) [Field k] (j : I) (x : LP k I) :
    muTau o 1 (ordinary k o (label (some j) 0)) x = 0 := by
  rw [muTau_split,at_theta,source_off o none (some j) _ (by simp),
    Weight.zero_wedge,zero_add]
  have z (i : I) : dL (some i) (blade {some j} (1:La k I)) = 0 := by
    rw [← up_zero k I,d_pure]
  simp only [z,Weight.zero_wedge,sum_const_zero,smul_zero]

theorem horizontal_collision (o : Labels I) (k : Type) [Field k] (i j : I) :
    CFSource.B o k (vector i) (label (some j) 0) (constant I 0) =
      if j=i then -1 else 0 := by
  rw [CFSource.B,bilateral,
    show deg (vector i)+1 = 0 by simp [deg,Weight.deg,vector],
    show deg (label (some j) 0)+1 = 1 by simp [deg,Weight.deg,label],
    hit_theta,reverse_theta,smul_zero,add_zero]
  split
  · rw [map_neg,read_ordinary,if_pos rfl]
  exact map_zero _

#print axioms derivative_vector
#print axioms derivative_at_vector
#print axioms hit_theta
#print axioms reverse_theta
#print axioms horizontal_collision
end Control
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
