import HigherReconstruction.D5Family
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Coefficient arithmetic of the actual (rationally normalized) D₅
family. In particular, N = 3 · 12^5 occurs in inverse powers, not as
an externally postulated compatibility of equations. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open MvPowerSeries (X C)
open Formal.V
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] (σ : k →+* F)
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

theorem scale_row (a : Row) : MvPowerSeries.map σ (rowS a) = rowS a := by
  induction a with
  | nil => rw [rowS,rowS,map_zero]
  | cons a t ih =>
    rw [rowS,rowS,map_add,map_mul,MvPowerSeries.map_C,MvPowerSeries.map_X,map_intCast,ih]

theorem scale_arc (c : k) (d : ℕ) (p : Dual) :
    MvPowerSeries.map σ (approxAt c d p) = approxAt (σ c) d p := by
  simp only [approxAt,rs,epsilon,map_add,map_mul,MvPowerSeries.map_C,scale_row,
    map_pow,map_inv₀,map_intCast]

theorem scale_roots (c : k) :
    (roots c).map (MvPowerSeries.map σ) = roots (σ c) := by
  rw [roots,roots,List.map_map]
  exact congrArg (fun f => List.map f cartan)
    (funext fun p => scale_arc σ c 1 p)

theorem scale_prod (c : k) : MvPowerSeries.map σ (P_c c) = P_c (σ c) := by
  rw [P_c,P_c,map_list_prod,scale_roots]

theorem scale_F (c : k) (a : S k) :
    MvPowerSeries.map σ (F_c c a) = F_c (σ c) (MvPowerSeries.map σ a) := by
  rw [F_c,F_c,map_list_prod,← scale_roots σ c,List.map_map,List.map_map]
  congr 1
  exact congrArg (fun f => List.map f (roots c))
    (funext fun p => by simp only [Function.comp_apply,map_sub,map_mul])

theorem scale_G (c : k) :
    MvPowerSeries.map σ (G_c c (X y)) = G_c (σ c) (X y) := by
  have v : (X y : S F) ≠ 0 := by
    intro a
    have v := congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) a
    rw [MvPowerSeries.coeff_X,if_pos rfl,map_zero] at v
    exact one_ne_zero v
  apply mul_left_cancel₀ v
  have h := congrArg (MvPowerSeries.map σ) (G_quotient c (X y))
  rw [map_mul,map_sub,scale_F,scale_F,map_zero,MvPowerSeries.map_X] at h
  exact h.trans (G_quotient (σ c) (X y)).symm

theorem scale_H (c : k) : MvPowerSeries.map σ (H_c c) = H_c (σ c) := by
  simp only [H_c,map_add,map_mul,map_pow,MvPowerSeries.map_X,map_ofNat,scale_prod,scale_G]

end First
end HigherReconstruction.D5Contact.Formal.Geometry
