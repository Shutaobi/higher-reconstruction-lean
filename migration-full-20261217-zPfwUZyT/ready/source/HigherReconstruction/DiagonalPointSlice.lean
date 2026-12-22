import HigherReconstruction.DiagonalPointLinear
import HigherReconstruction.DiagonalPointDepth
import HigherReconstruction.HHBarCharHyperProject

/-!
# Reduction of an actual closed element of the all-E₂₂ primitive corner
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
open MvPowerSeries FormalSeriesPartial CompletedDiagonalSpecialization DiagonalOrdinary
open Characteristic.K.Axis.MatrixBar
variable {k : Type u} [Field k] [Fintype I] {b : I → P k I} {s : Option I} {U : Set I}
open Characteristic.K.Axis.Hyper
universe w
variable {J : Type w} {T : Finset I} {y w : J → I} {x : ordinary k I}

structure Shape (s : Option I) (U : Set I) (b : I → P k I) : Prop where
  clean : ∀ i, constantCoeff (b i) = 0
  rest : ∀ j, j ∉ U → some j ≠ s → ∀ i, coeff (bump j) (b i) = 0
  sole : ∀ j, some j = s →
    coeff (bump j) (b j) ≠ 0 ∧ ∀ i, i ≠ j → coeff (bump j) (b i) = 0

theorem Shape.flat (d : Shape s U b) (j : I) (hj : j ∉ U) (e : some j ≠ s) :
    small k I (Vector.field j (DiagonalOrdinary.D b)) = lower k j := by
  rw [reduced_D j d.clean]
  simp only [d.rest j hj e,AddMonoidAlgebra.single_zero,zero_smul,Finset.sum_const_zero,add_zero]

theorem Shape.square (d : Shape s U b) (j : I) (e : some j = s) :
    ∃ r : Periodic k, IsUnit r ∧
      small k I (Vector.field j (DiagonalOrdinary.D b)) = lower k j + r • raise k j := by
  obtain ⟨u,v⟩ := d.sole j e
  let a := coeff (bump j) (b j)
  refine ⟨AddMonoidAlgebra.single (1 : ℤ) a,?_,?_⟩
  · refine isUnit_of_mul_eq_one _ (AddMonoidAlgebra.single (-1) a⁻¹) ?_
    rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,mul_inv_cancel₀ u]
    rfl
  · rw [reduced_D j d.clean,Finset.sum_eq_single j]
    · intro i _ hi
      rw [v i hi,AddMonoidAlgebra.single_zero,zero_smul]
    · simp

variable [Fintype J] (B : Blocks T b y w)

abbrev proj (B : Blocks T b y w) : ordinary k I := B.project (fun _ => true)

theorem lower_proj (i : J) : lower (P k I) (w i) * proj B = 0 := by
  have h := congrArg (fun z : ordinary k I => uPow k I 1 • z)
    (B.kill21 (fun _ => true) i rfl)
  dsimp only [e₂₁] at h
  rw [smul_mul_assoc,smul_smul,u_cancel,one_smul,smul_zero,
    Characteristic.Point.negmul,neg_eq_zero] at h
  exact h

theorem red_proj : small k I (proj B) 1 = 1 := by
  have h := change_on_basis (DiagonalOrdinary.origin k I) (proj B) (vacuum (Fintype.card I))
  rw [vacuum_pi,vacuum_pi,proj,B.vacuum,map_one (extChange _ _)] at h
  exact h

theorem actual_slice (d : Shape s (Set.range w) b)
    (hx : wt 0 x) (dx : delta (DiagonalOrdinary.D b) x = 0) (px : proj B * x = x) :
    Slice s (Set.range w) (small k I x) := by
  refine ⟨small_wt hx,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [← reduce_lower,← map_mul,← px,← mul_assoc,lower_proj,zero_mul,map_zero]
  · intro i hi e
    have h := comm_D i d.clean hx dx
    rw [d.flat i hi e] at h
    exact h
  · intro i hi
    obtain ⟨r,hr,he⟩ := d.square i hi
    exact ⟨r,hr,by rw [← he]; exact comm_D i d.clean hx dx⟩

#print axioms Shape.square
#print axioms lower_proj
#print axioms red_proj
#print axioms actual_slice
end HigherReconstruction.PointRecovery.Corner
end
