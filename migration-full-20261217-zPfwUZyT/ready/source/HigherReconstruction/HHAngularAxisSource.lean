import HigherReconstruction.HHAngularAxisSection
import HigherReconstruction.OddRoofPolyPure
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! The actual polyvector −u·h of §3.1, in the same coordinates as
the weighted Maurer–Cartan source. The scalar projection below is *not*
asserted to be the whole HKR operator on arbitrary polyvectors. Its
specialization captures every coefficient of this scalar source. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.Series
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.DiagonalClasses
open scoped Classical

def scalarSlot (p : Poly k I) : Cells k I 2 := fun n =>
  ⟨fun m => if m.count none = 0 then
    Weight.entry ⟨∅,1,indexOf m⟩ p • coordU k I 1 else 0, by
    intro m
    dsimp only
    split
    · rename_i e
      rw [e,Nat.cast_zero,add_zero]
      exact Submodule.smul_mem _ _ (period_grade 1)
    · exact Submodule.zero_mem _⟩

theorem scalar_source (h : MvPowerSeries I k) :
    scalarSlot (Weight.source h) = scalarCells h := by
  funext n
  apply Subtype.ext
  funext m
  simp only [scalarSlot,scalarCells,Weight.source_at]

theorem scalar_detect (h : MvPowerSeries I k) (j : Weight.Key I)
    (x : Weight.entry j (Weight.source h) ≠ 0) :
    ∃ (a : ↥(Smith.layer I j.e.degree)),
      a.val = j.e ∧
      (scalarSlot (Weight.source h) j.e.degree).val (pureCell a) =
        Weight.entry j (Weight.source h) • coordU k I 1 := by
  obtain ⟨s,r,_⟩ := (Weight.source_nonzero h j).mp x
  let a : ↥(Smith.layer I j.e.degree) := ⟨j.e,Smith.in_layer.mpr rfl⟩
  refine ⟨a,rfl,?_⟩
  rw [scalar_source,Weight.source_coeff,if_pos ⟨s,r⟩]
  simp [scalarCells,pure_zero,pure_index,a]

variable (P : Palette k I)

theorem source_row {h : MvPowerSeries I k}
    (hc : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (w : Fin n → P.S × ℤ) :
    (totalOperator P 2 (scalarSlot (Weight.source h)) n).val (letterTensor (P.basic ∘ w)) =
      P.basic.repr.symm (HigherReconstruction.Characteristic.Unfold.lift false P.g P.g 1
        (firstRow P h) (List.ofFn w)) := by
  rw [scalar_source]
  by_cases b : 3 ≤ n
  · exact (quantization_scalar P h b w).symm
  have r : averagedH P h n = 0 := by
    apply Finset.sum_eq_zero
    intro α _
    rw [Smith.cubic hc α.val (by rw [Smith.in_layer.mp α.property];omega),neg_zero,zero_smul]
  rw [pure_operator,r,LinearMap.zero_apply,smul_zero,first_unit,
    firstRow,dif_neg (by simpa only [List.length_map,List.length_ofFn] using b),
    map_zero,map_zero]

theorem source_coordinate (h : MvPowerSeries I k) (a : ↥(Smith.layer I n)) :
    (coordinates k I 2 (firstClass P 2 (scalarSlot (Weight.source h))) n).val (pureCell a) =
      (-MvPowerSeries.coeff a.val h) • coordU k I 1 := by
  rw [readTotal,scalar_source]
  simp [scalarCells,pure_zero,pure_index]

theorem detect_source (h g : MvPowerSeries I k)
    (z : firstClass P 2 (scalarSlot (Weight.source h)) =
      firstClass P 2 (scalarSlot (Weight.source g))) : h = g := by
  apply MvPowerSeries.ext
  intro e
  let a : ↥(Smith.layer I e.degree) := ⟨e,Smith.in_layer.mpr rfl⟩
  have v := source_coordinate P h a
  rw [z,source_coordinate] at v
  have m := congrArg (fun x : Exterior k I => coordU k I (-1) * x) v
  dsimp only at m
  rw [mul_smul_comm,mul_smul_comm,coordU_inv] at m
  exact (neg_inj.mp ((smul_left_injective k (one_ne : (1 : Exterior k I) ≠ 0)) m)).symm

#print axioms scalar_source
#print axioms scalar_detect
#print axioms source_row
#print axioms source_coordinate
#print axioms detect_source
end HigherReconstruction.ContactFormal.HKR.CF
