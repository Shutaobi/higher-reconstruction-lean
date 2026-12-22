import HigherReconstruction.HHBarCharResidualOdd
import HigherReconstruction.FormalShiftDerivatives
import HigherReconstruction.PeifferNodeSquareQuotient

/-! # The actual three removed axes and the zero one-variable residual column -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries FormalDiagonalHessian DiagonalMixed FormalSeriesPartial FormalShiftDerivatives
open Characteristic.K Characteristic.K.Axis Characteristic.K.Axis.Residual
universe u
variable (k : Type u) [Field k]

def column : Axes k → MvPowerSeries (Axes k) k
  | none => X (sq k)
  | some none => X (z k)
  | some (some _) => 0

def yrow : Line k → Axes k := fun _ => y k
def zrow : Line k → Axes k := fun _ => z k
def omitted := ({s k} : Finset (Axes k))

theorem splitting : Splits (quad k) (column k) := by
  unfold Splits
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option]
  simp [column,quad,sq,y,z,add_comm]

theorem adapted : Adapted (omitted k) (column k) := by
  constructor
  · intro i hi
    rw [omitted,Finset.mem_singleton] at hi
    subst i
    rfl
  · intro i hi j
    rw [omitted,Finset.mem_singleton] at hi
    subst i
    rcases j with _|(_|j) <;> simp [column,coord_X,sq,s,z]

theorem blocks : Hyper.Blocks (omitted k) (column k) (yrow k) (zrow k) where
  off _ := by simp [omitted,zrow,z,s]
  apart _ _ := by simp [yrow,zrow,y,z]
  inj := fun _ _ _ => Subsingleton.elim _ _
  col _ := rfl
  zero _ := rfl

abbrev removed := Characteristic.K.Axis.Residual.axes (yrow k) (zrow k) (some (sq k))

omit [Field k] in
theorem outside (i : Axes k) : i ∉ removed k ↔ i = s k := by
  rw [removed,mem_axes]
  rcases i with _|(_|(_|⟨⟨⟩⟩)) <;> simp [yrow,zrow,sq,y,z,s]

theorem layout : Layout (blocks k) (some (sq k)) where
  square i e := by rw [Option.some.inj e]; rfl
  residual _ _ j hj := by rw [(outside k j).mp hj]; exact map_zero _

def line : Line k ≃ Small.Rest (removed k) where
  toFun _ := ⟨s k,(outside k _).mpr rfl⟩
  invFun _ := ⟨()⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv x := Subtype.ext ((outside k x).mp x.2).symm

omit [Field k] in
theorem one_axis : Fintype.card (Small.Rest (removed k)) = 1 := by
  rw [← Fintype.card_congr (line k)]
  simp [Line]

theorem residual_zero : Layout.simple (column k) (yrow k) (zrow k) (some (sq k)) = 0 := by
  funext i
  change Small.shrinkP k (removed k) (column k i.1) = 0
  rw [(outside k _).mp i.2]
  exact map_zero _

variable [CharZero k] {α : k} (h : α*α = -1)
theorem corner_quasi : DiagonalTower.Quasi (((layout k).squareCorner h (adapted k)).f) :=
  (layout k).squareCorner_quasi h (adapted k)
theorem primitive_quasi :
    DiagonalTower.Quasi (((layout k).squarePrimitive h (adapted k) (splitting k)).f) :=
  (layout k).squarePrimitive_quasi h (adapted k) (splitting k)

#print axioms one_axis
#print axioms residual_zero
#print axioms primitive_quasi
#print axioms corner_quasi
end HigherReconstruction.ResidueDual.Node.Chart

